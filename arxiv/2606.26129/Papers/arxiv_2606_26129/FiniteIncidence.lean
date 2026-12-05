module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2606_26129.Defs

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Zify

/-!
# Finite Hermitian Incidence

Formalizes Section 21 of the source paper on finite Hermitian incidence over a quadratic
finite-field extension `𝔽_{q^2} / 𝔽_q` with Frobenius involution `a ↦ a^q`:

- Finite-field Frobenius trace surjectivity (`q`-element fibers) and norm surjectivity
  (`(q + 1)`-element nonzero fibers).
- Equivalence of every nondegenerate three-dimensional Hermitian form over `𝔽_{q^2} / 𝔽_q`
  with the standard split form `z₀ w₂* + z₁ w₁* + z₂ w₀*`, and orthogonal diagonalization of
  nondegenerate Hermitian planes `p⊥`.
- The Finite Hermitian Unital theorem: `|∂_q| = q^3 + 1`, `|𝒫_q| = q^2(q^2 - q + 1)`,
  chain size `q + 1`, unique chain through any two distinct null points, `q^2` chains through
  each null point, boundary chart equation `x + star x + y * star y = 0`, and norm-fiber
  equation `α N(u) + β N(v) = 0`.
- The Finite Incidence Double Count (`finite_incidence_double_count` and
  `finite_unital_factorization`): `q^2 (q^2 - q + 1)(q + 1) = (q^3 + 1) q^2`.
- The Order-Two Diagonal Model over `𝔽_4` and its counts (`9` null points, `12` anisotropic
  poles; `27` nonzero isotropic vectors, `36` anisotropic vectors). The concrete `𝔽_4` field
  realization and triangle calculation are in `FiniteIncidenceF4.lean`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_26129

public section

section PrivateHelpers

private theorem eq_zero_of_mul_star_eq_zero {K : Type*} [Field K] [StarRing K] {a : K}
    (h : a * star a = 0) : a = 0 :=
  (mul_eq_zero.mp h).elim id (fun h1 => by rw [← star_star a, h1, star_zero])

private theorem card_filter_poly_roots_le {ℓ : Type*} [Field ℓ] [Fintype ℓ] [DecidableEq ℓ]
    (p : Polynomial ℓ) (hp : p ≠ 0) :
    (Finset.univ.filter fun a : ℓ => p.eval a = 0).card ≤ p.natDegree := by
  have hsub : (Finset.univ.filter fun a : ℓ => p.eval a = 0) ⊆ p.roots.toFinset := fun a ha => by
    rw [Finset.mem_filter] at ha; rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact ha.2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))

private theorem exists_ne_zero_of_finrank_eq {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {n : ℕ} (hn : 0 < n) (h : Module.finrank K W = n) : ∃ v : W, v ≠ 0 := by
  have : Module.Finite K W := Module.finite_of_finrank_pos (by omega)
  exact (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp (by omega)

private theorem card_pair_set_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    {S : Set (α × β)} {T : Set α} (hT : ∀ p ∈ S, p.1 ∈ T) {c : ℕ}
    (hf : ∀ a ∈ T, Nat.card {b : β | (a, b) ∈ S} = c) : Nat.card S = Nat.card T * c := by
  classical
  let : Fintype α := Fintype.ofFinite α; let : Fintype β := Fintype.ofFinite β
  let s : Finset (α × β) := Finset.univ.filter (· ∈ S)
  let t : Finset α := Finset.univ.filter (· ∈ T)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]; change s.card = t.card * c
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := s) (t := t)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT p (Finset.mem_filter.mp hp).2⟩)]
  have hterm : ∀ a ∈ t, (s.filter (·.1 = a)).card = c := fun a ha => by
    have haT := (Finset.mem_filter.mp ha).2
    have hfa := hf a haT; rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfa; rw [← hfa]
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun x hx y hy hxy => ?_)
      (fun b hb => ⟨(a, b), by simp_all [s], rfl⟩)
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]; exact hp.1
    · simp only [Finset.mem_filter] at hx hy; exact Prod.ext (hx.2.trans hy.2.symm) hxy
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def projLinearEquiv {W : Type*} [AddCommGroup W] [Module K W] (g : V ≃ₗ[K] W) :
    Projectivization K V ≃ Projectivization K W where
  toFun := Projectivization.map g.toLinearMap g.injective
  invFun := Projectivization.map g.symm.toLinearMap g.symm.injective
  left_inv x := by induction x using Projectivization.ind with
    | h v hv => change Projectivization.mk K (g.symm (g v)) _ = Projectivization.mk K v hv; simp
  right_inv x := by induction x using Projectivization.ind with
    | h w hw => change Projectivization.mk K (g (g.symm w)) _ = Projectivization.mk K w hw; simp

private theorem projLinearEquiv_mk {W : Type*} [AddCommGroup W] [Module K W] (g : V ≃ₗ[K] W)
    (v : V) (hv : v ≠ 0) :
    projLinearEquiv g (Projectivization.mk K v hv) =
      Projectivization.mk K (g v) (g.map_ne_zero_iff.mpr hv) := by rfl

private theorem rep_mk_eq_smul (v : V) (hv : v ≠ 0) :
    ∃ a : Kˣ, (Projectivization.mk K v hv).rep = (a : K) • v := by
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp
    (Projectivization.mk_rep (Projectivization.mk K v hv)) with ⟨a, ha⟩; exact ⟨a, ha.symm⟩

private noncomputable def projScaleFactor (v : V) (hv : v ≠ 0) : Kˣ :=
  Classical.choose ((Projectivization.mk_eq_mk_iff K v (Projectivization.mk K v hv).rep hv
    (Projectivization.mk K v hv).rep_ne_zero).mp
    (Projectivization.mk_rep (Projectivization.mk K v hv)).symm)

private theorem projScaleFactor_spec (v : V) (hv : v ≠ 0) :
    ((projScaleFactor (K := K) v hv : Kˣ) : K) • (Projectivization.mk K v hv).rep = v :=
  Classical.choose_spec ((Projectivization.mk_eq_mk_iff K v (Projectivization.mk K v hv).rep hv
    (Projectivization.mk K v hv).rep_ne_zero).mp
    (Projectivization.mk_rep (Projectivization.mk K v hv)).symm)

private theorem finite_proj_of_finrank [Finite K] (hdim : Module.finrank K V = 3) :
    Finite (Projectivization K V) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 3) K V := Module.finBasisOfFinrankEq K V hdim
  have : Finite V := Finite.of_equiv _ b.equivFun.symm.toEquiv; exact inferInstance

private theorem card_vector_cone_of_proj [Fintype K] (P : V → Prop)
    (hscale : ∀ (c : K) (v : V), c ≠ 0 → (P (c • v) ↔ P v)) :
    Nat.card {v : V | v ≠ 0 ∧ P v} =
      Nat.card {x : Projectivization K V |
        ∃ (v : V) (hv : v ≠ 0), x = Projectivization.mk K v hv ∧ P v} * (Fintype.card K - 1) := by
  classical
  let Q : Set (Projectivization K V) :=
    {x | ∃ (v : V) (hv : v ≠ 0), x = Projectivization.mk K v hv ∧ P v}
  have hrep_P : ∀ x : Q, P x.1.rep := fun x => by
    rcases x.2 with ⟨v, hv, heq, hPv⟩
    have hmk : Projectivization.mk K x.1.rep x.1.rep_ne_zero = Projectivization.mk K v hv := by
      rw [Projectivization.mk_rep, heq]
    rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk with ⟨a, ha⟩
    have ha' : (a : K) • v = x.1.rep := ha; rwa [← ha', hscale (a : K) v a.ne_zero]
  let e : Q × Kˣ ≃ {v : V | v ≠ 0 ∧ P v} :=
    { toFun := fun xa => ⟨(xa.2 : K) • xa.1.1.rep,
        smul_ne_zero xa.2.ne_zero xa.1.1.rep_ne_zero,
        (hscale (xa.2 : K) xa.1.1.rep xa.2.ne_zero).mpr (hrep_P xa.1)⟩
      invFun := fun v =>
        (⟨Projectivization.mk K v.1 v.2.1, ⟨v.1, v.2.1, rfl, v.2.2⟩⟩, projScaleFactor v.1 v.2.1)
      left_inv := fun ⟨x, a⟩ => by
        set w : V := (a : K) • x.1.rep; have hw : w ≠ 0 := smul_ne_zero a.ne_zero x.1.rep_ne_zero
        have hmk : Projectivization.mk K w hw = x.1 := by
          rw [← Projectivization.mk_rep x.1, Projectivization.mk_eq_mk_iff]; exact ⟨a, rfl⟩
        apply Prod.ext (Subtype.ext hmk)
        have hspec := projScaleFactor_spec (K := K) w hw
        rw [show (Projectivization.mk K w hw).rep = x.1.rep by rw [hmk]] at hspec
        have h0 : (((projScaleFactor (K := K) w hw : Kˣ) : K) - (a : K)) • x.1.rep = 0 := by
          rw [sub_smul, hspec, sub_self]
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right x.1.rep_ne_zero))
      right_inv := fun v => Subtype.ext (projScaleFactor_spec (K := K) v.1 v.2.1) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units]

end PrivateHelpers

section QuadraticFiniteField

/-- The fixed subfield `{a : ℓ | star a = a}` of an involutive field `ℓ`. -/
def fixedField (ℓ : Type*) [Field ℓ] [StarRing ℓ] : Subfield ℓ where
  carrier := {a : ℓ | star a = a}
  zero_mem' := star_zero ℓ
  one_mem' := star_one ℓ
  add_mem' {a b} ha hb := by change star (a + b) = a + b; rw [star_add, ha, hb]
  neg_mem' {a} ha := by change star (-a) = -a; rw [star_neg, ha]
  mul_mem' {a b} ha hb := by change star (a * b) = a * b; rw [star_mul, ha, hb, mul_comm]
  inv_mem' {a} ha := by change star a⁻¹ = a⁻¹; rw [star_inv₀, ha]

variable {ℓ : Type*} [Field ℓ] [StarRing ℓ]

@[simp]
theorem mem_fixedField_iff (a : ℓ) : a ∈ fixedField ℓ ↔ star a = a := Iff.rfl

private def normUnitsHom : ℓˣ →* (fixedField ℓ)ˣ where
  toFun u :=
    { val := ⟨scalarNorm (u : ℓ), scalarNorm_star_self (u : ℓ)⟩
      inv := ⟨scalarNorm ((u⁻¹ : ℓˣ) : ℓ), scalarNorm_star_self ((u⁻¹ : ℓˣ) : ℓ)⟩
      val_inv := by
        ext; change scalarNorm (u : ℓ) * scalarNorm ((u⁻¹ : ℓˣ) : ℓ) = 1
        rw [← scalarNorm_mul, Units.mul_inv, scalarNorm_one]
      inv_val := by
        ext; change scalarNorm ((u⁻¹ : ℓˣ) : ℓ) * scalarNorm (u : ℓ) = 1
        rw [← scalarNorm_mul, Units.inv_mul, scalarNorm_one] }
  map_one' := by ext; exact scalarNorm_one
  map_mul' u v := by ext; exact scalarNorm_mul (u : ℓ) (v : ℓ)

private def traceAddHom : ℓ →+ fixedField ℓ where
  toFun x := ⟨x + star x, by
    change star (x + star x) = x + star x; rw [star_add, star_star, add_comm]⟩
  map_zero' := by ext; simp
  map_add' x y := by
    ext; change x + y + star (x + y) = (x + star x) + (y + star y); rw [star_add]; ring

private theorem card_fixedField_le [Finite ℓ] {q : ℕ} (hq : 2 ≤ q)
    (hstar : ∀ a : ℓ, star a = a ^ q) : Nat.card (fixedField ℓ) ≤ q := by
  classical
  let : Fintype ℓ := Fintype.ofFinite ℓ
  let p : Polynomial ℓ := Polynomial.X ^ q - Polynomial.X
  have hp0 : p ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : Polynomial ℓ => f.coeff q) h0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    split_ifs at hc <;> first | omega | simp at hc
  have hdeg : p.natDegree ≤ q := (Polynomial.natDegree_sub_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : (Finset.univ.filter (· ∈ fixedField ℓ)) = Finset.univ.filter (p.eval · = 0) := by
    ext a; simp [p, sub_eq_zero, hstar a]
  rw [heq]; exact (card_filter_poly_roots_le p hp0).trans hdeg

private theorem card_ker_normUnitsHom_le [Finite ℓ] {q : ℕ} (hstar : ∀ a : ℓ, star a = a ^ q) :
    Nat.card (normUnitsHom (ℓ := ℓ)).ker ≤ q + 1 := by
  classical
  let : Fintype ℓ := Fintype.ofFinite ℓ
  let p : Polynomial ℓ := Polynomial.X ^ (q + 1) - 1
  have hp0 : p ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : Polynomial ℓ => f.coeff (q + 1)) h0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_zero] at hc
    split_ifs at hc <;> first | omega | simp at hc
  have hdeg : p.natDegree ≤ q + 1 := (Polynomial.natDegree_sub_le _ _).trans (by
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; exact max_le le_rfl (Nat.zero_le _))
  let s : Finset ℓ := Finset.univ.filter fun a : ℓ => p.eval a = 0
  let f : (normUnitsHom (ℓ := ℓ)).ker → s := fun u => ⟨(u.1 : ℓ), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by
      have h1 : scalarNorm (u.1 : ℓ) = 1 := congrArg (fun x : (fixedField ℓ)ˣ => (x.1 : ℓ)) u.2
      rwa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero, pow_succ', ← hstar (u.1 : ℓ), ← scalarNorm_def]⟩⟩
  rw [Nat.card_eq_fintype_card]
  have hle1 : Fintype.card (normUnitsHom (ℓ := ℓ)).ker ≤ s.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f
      (fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h)))
  exact hle1.trans ((card_filter_poly_roots_le p hp0).trans hdeg)

variable [Fintype ℓ]

private theorem normUnitsHom_cards {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2) (hstar : ∀ a : ℓ, star a = a ^ q) :
    Nat.card (normUnitsHom (ℓ := ℓ)).ker = q + 1 ∧
      Nat.card (normUnitsHom (ℓ := ℓ)).range = q - 1 ∧ Nat.card (fixedField ℓ) = q := by
  classical
  have hker_le := card_ker_normUnitsHom_le hstar; have hfix_le := card_fixedField_le hq hstar
  have hrange_le_u : Nat.card (normUnitsHom (ℓ := ℓ)).range ≤ Nat.card (fixedField ℓ) - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_units]
    exact Fintype.card_subtype_le _
  have hrange_le := hrange_le_u.trans (Nat.sub_le_sub_right hfix_le 1)
  have hprod : Nat.card (normUnitsHom (ℓ := ℓ)).ker *
      Nat.card (normUnitsHom (ℓ := ℓ)).range = q ^ 2 - 1 := by
    have heq := Subgroup.card_mul_index (normUnitsHom (ℓ := ℓ)).ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (normUnitsHom (ℓ := ℓ))).toEquiv,
      Nat.card_eq_fintype_card (α := ℓˣ), Fintype.card_units, hcard] at heq; exact heq
  have hfac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hker_eq : Nat.card (normUnitsHom (ℓ := ℓ)).ker = q + 1 := by
    by_contra hne
    have hlt := (Nat.mul_le_mul_left _ hrange_le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hker_le hne) (by omega))
    rw [hprod, ← hfac] at hlt; exact lt_irrefl _ hlt
  have hrange_eq : Nat.card (normUnitsHom (ℓ := ℓ)).range = q - 1 :=
    mul_left_cancel₀ (by omega : q + 1 ≠ 0) (by rw [hker_eq] at hprod; rw [hprod, ← hfac])
  have hfix_pos : 1 ≤ Nat.card (fixedField ℓ) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  rw [hrange_eq] at hrange_le_u; exact ⟨hker_eq, hrange_eq, by omega⟩

/-- The fixed subfield `k = {a ∈ ℓ | a^q = a}` has cardinality `q`. -/
theorem card_fixedField {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) : Nat.card (fixedField ℓ) = q :=
  (normUnitsHom_cards hq hcard hstar).2.2

/-- The finite-field norm `N(a) = a * star a` maps `ℓˣ` surjectively onto `kˣ`. -/
theorem scalarNorm_surjective_fixedField {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) {c : ℓ} (hc0 : c ≠ 0) (hc : star c = c) :
    ∃ u : ℓ, scalarNorm u = c := by
  classical
  have hcards := normUnitsHom_cards hq hcard hstar
  have hrange_top : (normUnitsHom (ℓ := ℓ)).range = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [hcards.2.1, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hcards.2.2])
  let cU : (fixedField ℓ)ˣ := Units.mk0 ⟨c, hc⟩ (fun h0 => hc0 (congrArg Subtype.val h0))
  rcases (by rw [hrange_top]; trivial : cU ∈ (normUnitsHom (ℓ := ℓ)).range) with ⟨u, hu⟩
  exact ⟨(u : ℓ), congrArg (fun x : (fixedField ℓ)ˣ => (x.1 : ℓ)) hu⟩

/-- Every nonzero fiber `{u ∈ ℓ | N(u) = c}` (`c ∈ kˣ`) has cardinality `q + 1`. -/
theorem card_scalarNorm_fiber {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) {c : ℓ} (hc0 : c ≠ 0) (hc : star c = c) :
    Nat.card {u : ℓ | scalarNorm u = c} = q + 1 := by
  classical
  rcases scalarNorm_surjective_fixedField hq hcard hstar hc0 hc with ⟨u₀, hu₀⟩
  have hu₀_ne : u₀ ≠ 0 := fun h0 => hc0 (by rw [← hu₀, h0, scalarNorm_zero])
  let e : (normUnitsHom (ℓ := ℓ)).ker ≃ {u : ℓ | scalarNorm u = c} :=
    { toFun := fun x => ⟨(x.1 : ℓ) * u₀, by
        have hx1 : scalarNorm (x.1 : ℓ) = 1 :=
          congrArg (fun y : (fixedField ℓ)ˣ => (y.1 : ℓ)) x.2
        change scalarNorm ((x.1 : ℓ) * u₀) = c; rw [scalarNorm_mul, hx1, one_mul, hu₀]⟩
      invFun := fun y =>
        let hy_ne : y.1 ≠ 0 := fun h0 => hc0 (by
          have hy : scalarNorm y.1 = c := y.2; rw [h0, scalarNorm_zero] at hy; exact hy.symm)
        ⟨Units.mk0 (y.1 * u₀⁻¹) (mul_ne_zero hy_ne (inv_ne_zero hu₀_ne)), by
          change normUnitsHom (Units.mk0 (y.1 * u₀⁻¹) _) = 1; ext
          change scalarNorm (y.1 * u₀⁻¹) = 1; have hy : scalarNorm y.1 = c := y.2
          rw [scalarNorm_mul, hy, scalarNorm_def, star_inv₀, ← mul_inv, ← scalarNorm_def, hu₀,
            mul_inv_cancel₀ hc0]⟩
      left_inv := fun x => by ext; change (x.1 : ℓ) * u₀ * u₀⁻¹ = (x.1 : ℓ); simp [hu₀_ne]
      right_inv := fun y => by ext; change y.1 * u₀⁻¹ * u₀ = y.1; simp [hu₀_ne] }
  rw [← Nat.card_congr e]; exact (normUnitsHom_cards hq hcard hstar).1

private theorem traceAddHom_cards {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) :
    Nat.card (traceAddHom (ℓ := ℓ)).ker = q ∧ Nat.card (traceAddHom (ℓ := ℓ)).range = q := by
  classical
  let p : Polynomial ℓ := Polynomial.X ^ q + Polynomial.X
  have hp0 : p ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : Polynomial ℓ => f.coeff q) h0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    split_ifs at hc <;> first | omega | simp at hc
  have hdeg : p.natDegree ≤ q := (Polynomial.natDegree_add_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega)
  have hker_le : Nat.card (traceAddHom (ℓ := ℓ)).ker ≤ q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : Finset.univ.filter (· ∈ (traceAddHom (ℓ := ℓ)).ker) =
        Finset.univ.filter (p.eval · = 0) := by
      ext a; simp [p, traceAddHom, Subtype.ext_iff, hstar a, add_comm]
    rw [heq]; exact (card_filter_poly_roots_le p hp0).trans hdeg
  have hrange_le : Nat.card (traceAddHom (ℓ := ℓ)).range ≤ q := by
    rw [← card_fixedField hq hcard hstar, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hprod :
      Nat.card (traceAddHom (ℓ := ℓ)).ker * Nat.card (traceAddHom (ℓ := ℓ)).range = q ^ 2 := by
    have heq := AddSubgroup.card_mul_index (traceAddHom (ℓ := ℓ)).ker
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (traceAddHom (ℓ := ℓ))).toEquiv,
      Nat.card_eq_fintype_card (α := ℓ), hcard] at heq; exact heq
  have hker_eq : Nat.card (traceAddHom (ℓ := ℓ)).ker = q := by
    by_contra hne
    have hlt := (Nat.mul_le_mul_left _ hrange_le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hker_le hne) (by omega))
    rw [hprod, ← sq] at hlt; exact lt_irrefl _ hlt
  exact ⟨hker_eq,
    mul_left_cancel₀ (by omega : q ≠ 0) (by rw [hker_eq] at hprod; rw [hprod, sq])⟩

/-- The Frobenius trace `x ↦ x + star x` maps `ℓ` surjectively onto the fixed subfield `k`. -/
theorem trace_surjective_fixedField {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) {c : ℓ} (hc : star c = c) : ∃ x : ℓ, x + star x = c := by
  classical
  have hrange_top : (traceAddHom (ℓ := ℓ)).range = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by
    rw [(traceAddHom_cards hq hcard hstar).2, card_fixedField hq hcard hstar])
  rcases (by rw [hrange_top]; trivial :
      (⟨c, hc⟩ : fixedField ℓ) ∈ (traceAddHom (ℓ := ℓ)).range) with ⟨x, hx⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- Every trace fiber `{x ∈ ℓ | x + star x = c}` (`c ∈ k`) has cardinality `q`. -/
theorem card_trace_fiber {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card ℓ = q ^ 2)
    (hstar : ∀ a : ℓ, star a = a ^ q) {c : ℓ} (hc : star c = c) :
    Nat.card {x : ℓ | x + star x = c} = q := by
  classical
  rcases trace_surjective_fixedField hq hcard hstar hc with ⟨x₀, hx₀⟩
  let e : (traceAddHom (ℓ := ℓ)).ker ≃ {x : ℓ | x + star x = c} :=
    { toFun := fun a => ⟨a.1 + x₀, by
        have ha : a.1 + star a.1 = 0 := congrArg Subtype.val a.2
        change (a.1 + x₀) + star (a.1 + x₀) = c; rw [star_add]; linear_combination ha + hx₀⟩
      invFun := fun y => ⟨y.1 - x₀, by
        change traceAddHom (y.1 - x₀) = 0; ext; have hy : y.1 + star y.1 = c := y.2
        change (y.1 - x₀) + star (y.1 - x₀) = 0; rw [star_sub]; linear_combination hy - hx₀⟩
      left_inv := fun a => by ext; simp
      right_inv := fun y => by ext; simp }
  rw [← Nat.card_congr e]; exact (traceAddHom_cards hq hcard hstar).1

end QuadraticFiniteField

section NondegenerateHermitian

/-- Nondegeneracy of a sesquilinear form `h` (left radical is trivial). -/
def IsNondegenerateHerm {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    (h : V →ₗ[K] V →ₗ⋆[K] K) : Prop :=
  ∀ z : V, (∀ w : V, h z w = 0) → z = 0

/-- The standard split rank-three Hermitian form `z₀ w₂* + z₁ w₁* + z₂ w₀*` on `ℓ³`. -/
def splitFiniteForm (ℓ : Type*) [Field ℓ] [StarRing ℓ] :
    (Fin 3 → ℓ) →ₗ[ℓ] (Fin 3 → ℓ) →ₗ⋆[ℓ] ℓ where
  toFun z :=
    { toFun := fun w => z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0)
      map_add' := fun _ _ => by simp only [Pi.add_apply, star_add]; ring
      map_smul' := fun c _ => by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul, show starRingEnd ℓ c = star c from rfl]
        ring }
  map_add' _ _ := by
    ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]; ring
  map_smul' _ _ := by
    ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem splitFiniteForm_apply (ℓ : Type*) [Field ℓ] [StarRing ℓ] (z w : Fin 3 → ℓ) :
    splitFiniteForm ℓ z w = z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0) := by rfl

theorem isHermitianForm_splitFiniteForm (ℓ : Type*) [Field ℓ] [StarRing ℓ] :
    IsHermitianForm (splitFiniteForm ℓ) := by
  rw [isHermitianForm_iff]; intro z w
  simp only [splitFiniteForm_apply, star_add, star_mul, star_star]; ring

theorem isNondegenerateHerm_splitFiniteForm (ℓ : Type*) [Field ℓ] [StarRing ℓ] :
    IsNondegenerateHerm (splitFiniteForm ℓ) := by
  intro z hz; ext i; fin_cases i
  · simpa [splitFiniteForm_apply] using hz ![0, 0, 1]
  · simpa [splitFiniteForm_apply] using hz ![0, 1, 0]
  · simpa [splitFiniteForm_apply] using hz ![1, 0, 0]

/-- The diagonal rank-three Hermitian form `z₀ w₀* + z₁ w₁* + z₂ w₂*` on `K³`. -/
def diagHermForm (K : Type*) [Field K] [StarRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ⋆[K] K where
  toFun z :=
    { toFun := fun w => z 0 * star (w 0) + z 1 * star (w 1) + z 2 * star (w 2)
      map_add' := fun _ _ => by simp only [Pi.add_apply, star_add]; ring
      map_smul' := fun c _ => by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul, show starRingEnd K c = star c from rfl]
        ring }
  map_add' _ _ := by
    ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]; ring
  map_smul' _ _ := by
    ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem diagHermForm_apply (K : Type*) [Field K] [StarRing K] (z w : Fin 3 → K) :
    diagHermForm K z w = z 0 * star (w 0) + z 1 * star (w 1) + z 2 * star (w 2) := by rfl

theorem isHermitianForm_diagHermForm (K : Type*) [Field K] [StarRing K] :
    IsHermitianForm (diagHermForm K) := by
  rw [isHermitianForm_iff]; intro z w; simp only [diagHermForm_apply, star_add, star_mul, star_star]

theorem isNondegenerateHerm_diagHermForm (K : Type*) [Field K] [StarRing K] :
    IsNondegenerateHerm (diagHermForm K) := by
  intro z hz; ext i; fin_cases i
  · simpa [diagHermForm_apply] using hz ![1, 0, 0]
  · simpa [diagHermForm_apply] using hz ![0, 1, 0]
  · simpa [diagHermForm_apply] using hz ![0, 0, 1]

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem isNondegenerateHerm_iff (h : V →ₗ[K] V →ₗ⋆[K] K) :
    IsNondegenerateHerm h ↔ ∀ z : V, (∀ w : V, h z w = 0) → z = 0 := Iff.rfl

theorem IsNondegenerateHerm.right {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (hnd : IsNondegenerateHerm h) {w : V} (hw : ∀ z : V, h z w = 0) : w = 0 :=
  hnd w fun z => (hh.eq_zero_comm).mp (hw z)

private def restrictHerm (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V) : W →ₗ[K] W →ₗ⋆[K] K where
  toFun z := { toFun := fun w => h z.1 w.1, map_add' := fun _ _ => by simp
               map_smul' := fun _ _ => by simp }
  map_add' _ _ := by ext w; simp
  map_smul' _ _ := by ext w; simp

private theorem isHermitianForm_restrictHerm {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (W : Submodule K V) : IsHermitianForm (restrictHerm h W) := by
  rw [isHermitianForm_iff]; intro z w; exact hh.star_apply z.1 w.1

private theorem isCompl_span_hermOrth {h : V →ₗ[K] V →ₗ⋆[K] K} {p : V} (hp : h p p ≠ 0) :
    IsCompl (Submodule.span K ({p} : Set V)) (hermOrth h p) := by
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x hx
    rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
    have hx2 : h (c • p) p = 0 := (mem_hermOrth_iff h p (c • p)).mp hx.2
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hx2
    simp [(mul_eq_zero.mp hx2).resolve_right hp]
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro z; rw [Submodule.mem_sup]
    refine ⟨(h z p / h p p) • p, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      z - (h z p / h p p) • p, ?_, add_sub_cancel _ _⟩
    rw [mem_hermOrth_iff, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]

private theorem finrank_hermOrth_add_one [FiniteDimensional K V] {h : V →ₗ[K] V →ₗ⋆[K] K} {p : V}
    (hp : h p p ≠ 0) : Module.finrank K (hermOrth h p) + 1 = Module.finrank K V := by
  have hp0 : p ≠ 0 := fun h0 => hp (by subst h0; simp)
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_span_hermOrth hp)
  rwa [finrank_span_singleton hp0, add_comm] at hsum

private theorem isNondegenerateHerm_restrict_hermOrth {h : V →ₗ[K] V →ₗ⋆[K] K}
    (hnd : IsNondegenerateHerm h) {p : V} (hp : h p p ≠ 0) :
    IsNondegenerateHerm (restrictHerm h (hermOrth h p)) := by
  intro z hz; ext; apply hnd z.1; intro w
  have hw_mem : w ∈ Submodule.span K ({p} : Set V) ⊔ hermOrth h p := by
    rw [(isCompl_span_hermOrth hp).sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hw_mem with ⟨u, hu, v, hv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hzp : h z.1 p = 0 := (mem_hermOrth_iff h p z.1).mp z.2
  rw [map_add, map_smulₛₗ, hzp, smul_zero, zero_add]; exact hz ⟨v, hv⟩

private theorem exists_anisotropic [Fintype K] {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (hnd : IsNondegenerateHerm h) {v₀ : V} (hv₀ : v₀ ≠ 0) : ∃ v : V, h v v ≠ 0 := by
  by_contra hall; push Not at hall
  have hne : ¬ ∀ w : V, h v₀ w = 0 := fun h0 => hv₀ (hnd v₀ h0)
  push Not at hne; rcases hne with ⟨w, hw⟩; set u : V := (h v₀ w)⁻¹ • v₀
  have huw : h u w = 1 := by simp [u, inv_mul_cancel₀ hw]
  have hwu : h w u = 1 := by rw [← hh.star_apply u w, huw, star_one]
  rcases trace_surjective_fixedField hq hcard hstar (star_one K) with ⟨a, ha⟩
  have hself := hall (a • u + w)
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, hall u, hall w, huw, hwu, mul_zero, mul_one, zero_add, add_zero,
    show starRingEnd K a = star a from rfl] at hself
  rw [add_comm, hself] at ha; exact one_ne_zero ha.symm

private theorem exists_unit_vector [Fintype K] {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (hnd : IsNondegenerateHerm h) {v₀ : V} (hv₀ : v₀ ≠ 0) : ∃ e : V, h e e = 1 := by
  rcases exists_anisotropic hq hcard hstar hh hnd hv₀ with ⟨v, hv⟩
  rcases scalarNorm_surjective_fixedField hq hcard hstar (inv_ne_zero hv)
    (by rw [star_inv₀, hh.self_star v]) with ⟨a, ha⟩
  refine ⟨a • v, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul,
    show starRingEnd K a = star a from rfl]
  calc star a * (a * h v v) = scalarNorm a * h v v := by rw [scalarNorm_def]; ring
    _ = (h v v)⁻¹ * h v v := by rw [ha]
    _ = 1 := inv_mul_cancel₀ hv

/-- Diagonalized Hermitian plane formula: in an orthogonal basis `(e₁, e₂)` of `p⊥`,
`h(u e₁ + v e₂, u e₁ + v e₂) = α N(u) + β N(v)`. -/
theorem diagPlane_self_eq_norm_sum {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) {e₁ e₂ : V}
    (horth : h e₁ e₂ = 0) (u v : K) :
    h (u • e₁ + v • e₂) (u • e₁ + v • e₂) = h e₁ e₁ * scalarNorm u + h e₂ e₂ * scalarNorm v := by
  have horth' : h e₂ e₁ = 0 := (hh.eq_zero_comm).mp horth
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, horth, horth', mul_zero, add_zero, zero_add, scalarNorm_def,
    show starRingEnd K u = star u from rfl, show starRingEnd K v = star v from rfl]; ring

/-- Norm-fiber equation on a diagonalized Hermitian plane with `v = 1`:
`α N(r) + β = 0 ↔ N(r) = -β / α`. -/
theorem diagPlane_null_norm_fiber {α β : K} (hα : α ≠ 0) (r : K) :
    α * scalarNorm r + β = 0 ↔ scalarNorm r = -(β / α) := by
  constructor
  · intro h0
    calc scalarNorm r = α⁻¹ * (α * scalarNorm r) := (inv_mul_cancel_left₀ hα _).symm
      _ = α⁻¹ * (-β) := by rw [eq_neg_of_add_eq_zero_left h0]
      _ = -(β / α) := by rw [div_eq_inv_mul]; ring
  · intro hr; rw [hr]; field_simp [hα]; ring

/-- Every nondegenerate Hermitian plane `p⊥` (of a nonisotropic pole `p` in a 3D space over
`𝔽_{q^2}/𝔽_q`) admits an orthogonal basis `(e₁, e₂)` with `α = h(e₁, e₁) ≠ 0`, `β = h(e₂, e₂) ≠ 0`.
-/
theorem exists_orth_basis_hermOrth [Fintype K] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card K = q ^ 2) (hstar : ∀ a : K, star a = a ^ q)
    (hdim : Module.finrank K V = 3) {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (hnd : IsNondegenerateHerm h) {p : V} (hp : h p p ≠ 0) :
    ∃ (e₁ e₂ : V), e₁ ∈ hermOrth h p ∧ e₂ ∈ hermOrth h p ∧ h e₁ e₂ = 0 ∧
      h e₁ e₁ ≠ 0 ∧ h e₂ e₂ ≠ 0 ∧ ∀ z ∈ hermOrth h p, ∃! uv : K × K, z = uv.1 • e₁ + uv.2 • e₂ := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hdimW : Module.finrank K (hermOrth h p) = 2 := by have := finrank_hermOrth_add_one hp; omega
  rcases exists_ne_zero_of_finrank_eq (by omega) hdimW with ⟨v₀, hv₀⟩
  let hW := restrictHerm h (hermOrth h p)
  have hhW := isHermitianForm_restrictHerm hh (hermOrth h p)
  have hndW := isNondegenerateHerm_restrict_hermOrth hnd hp
  rcases exists_anisotropic hq hcard hstar hhW hndW hv₀ with ⟨e₁, he₁⟩
  have hdimU : Module.finrank K (hermOrth hW e₁) = 1 := by
    have := finrank_hermOrth_add_one (h := hW) he₁; omega
  rcases exists_ne_zero_of_finrank_eq (by omega) hdimU with ⟨e₂', he₂'0⟩
  rcases exists_anisotropic hq hcard hstar (isHermitianForm_restrictHerm hhW _)
    (isNondegenerateHerm_restrict_hermOrth hndW he₁) he₂'0 with ⟨e₂, he₂⟩
  have h21 : h e₂.1.1 e₁.1 = 0 := (mem_hermOrth_iff hW e₁ e₂.1).mp e₂.2
  have horth12 : h e₁.1 e₂.1.1 = 0 := (hh.eq_zero_comm).mp h21
  refine ⟨e₁.1, e₂.1.1, e₁.2, e₂.1.2, horth12, he₁, he₂, fun z hz => ?_⟩
  rcases Submodule.mem_sup.mp (show (⟨z, hz⟩ : hermOrth h p) ∈ Submodule.span K ({e₁} : Set _) ⊔
      hermOrth hW e₁ by rw [(isCompl_span_hermOrth (h := hW) he₁).sup_eq_top]; trivial)
    with ⟨a, ha, b, hb, hab⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨u, rfl⟩
  have he₂_ne : (⟨e₂.1, e₂.2⟩ : hermOrth hW e₁) ≠ 0 := fun h0 =>
    he₂ (by change h e₂.1.1 e₂.1.1 = 0; rw [congrArg (fun t => t.1.1) h0]; simp)
  have hspanU : Submodule.span K ({e₂} : Set (hermOrth hW e₁)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he₂_ne, hdimU])
  rcases Submodule.mem_span_singleton.mp (show (⟨b, hb⟩ : hermOrth hW e₁) ∈
      Submodule.span K ({e₂} : Set _) by rw [hspanU]; trivial) with ⟨v, hv⟩
  have hz_eq : z = u • e₁.1 + v • e₂.1.1 := by
    have h1 : u • e₁.1 + b.1 = z := congrArg Subtype.val hab
    have h2 : v • e₂.1.1 = b.1 := congrArg (fun t : hermOrth hW e₁ => t.1.1) hv
    rw [← h1, ← h2]
  refine ⟨(u, v), hz_eq, ?_⟩; rintro ⟨u', v'⟩ hz'
  have hpair (x y : K) (hxy : z = x • e₁.1 + y • e₂.1.1) :
      h z e₁.1 = x * h e₁.1 e₁.1 ∧ h z e₂.1.1 = y * h e₂.1.1 e₂.1.1 := by
    constructor <;> rw [hxy] <;> simp [map_add, map_smul, smul_eq_mul, h21, horth12]
  have hp1 := hpair u v hz_eq; have hp2 := hpair u' v' hz'
  exact Prod.ext (mul_right_cancel₀ he₁ (hp2.1.symm.trans hp1.1))
    (mul_right_cancel₀ he₂ (hp2.2.symm.trans hp1.2))

/-- Every nondegenerate Hermitian form on a three-dimensional vector space over `𝔽_{q^2} / 𝔽_q`
is isometric to the standard split form `z₀ w₂* + z₁ w₁* + z₂ w₀*`. -/
theorem exists_splitFiniteForm_isometry [Fintype K] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card K = q ^ 2) (hstar : ∀ a : K, star a = a ^ q)
    (hdim : Module.finrank K V = 3) {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (hnd : IsNondegenerateHerm h) :
    ∃ e : V ≃ₗ[K] (Fin 3 → K), ∀ z w : V, h z w = splitFiniteForm K (e z) (e w) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  rcases exists_ne_zero_of_finrank_eq (by omega) hdim with ⟨v₀, hv₀⟩
  rcases exists_unit_vector hq hcard hstar hh hnd hv₀ with ⟨e₀, he₀⟩
  have he₀_ne : h e₀ e₀ ≠ 0 := by rw [he₀]; exact one_ne_zero
  have hdimW : Module.finrank K (hermOrth h e₀) = 2 := by
    have := finrank_hermOrth_add_one he₀_ne; omega
  rcases exists_ne_zero_of_finrank_eq (n := 2) (by omega) hdimW with ⟨v₁, hv₁⟩
  let hW := restrictHerm h (hermOrth h e₀)
  have hhW := isHermitianForm_restrictHerm hh (hermOrth h e₀)
  have hndW := isNondegenerateHerm_restrict_hermOrth hnd he₀_ne
  rcases exists_unit_vector hq hcard hstar hhW hndW hv₁ with ⟨e₁, he₁⟩
  have he₁_ne : hW e₁ e₁ ≠ 0 := by rw [he₁]; exact one_ne_zero
  have hdimU : Module.finrank K (hermOrth hW e₁) = 1 := by
    have := finrank_hermOrth_add_one (h := hW) he₁_ne; omega
  rcases exists_ne_zero_of_finrank_eq (n := 1) (by omega) hdimU with ⟨v₂, hv₂⟩
  rcases exists_unit_vector hq hcard hstar (isHermitianForm_restrictHerm hhW _)
    (isNondegenerateHerm_restrict_hermOrth hndW he₁_ne) hv₂ with ⟨e₂, he₂⟩
  have he₂' : h e₂.1.1 e₂.1.1 = 1 := he₂
  have h10 : h e₁.1 e₀ = 0 := (mem_hermOrth_iff h e₀ e₁.1).mp e₁.2
  have h01 : h e₀ e₁.1 = 0 := (hh.eq_zero_comm).mp h10
  have h20 : h e₂.1.1 e₀ = 0 := (mem_hermOrth_iff h e₀ e₂.1.1).mp e₂.1.2
  have h21 : h e₂.1.1 e₁.1 = 0 := (mem_hermOrth_iff hW e₁ e₂.1).mp e₂.2
  have h02 : h e₀ e₂.1.1 = 0 := (hh.eq_zero_comm).mp h20
  have hneg1_star : star (-1 : K) = -1 := by rw [star_neg, star_one]
  rcases scalarNorm_surjective_fixedField hq hcard hstar (neg_ne_zero.mpr one_ne_zero) hneg1_star
    with ⟨a, ha⟩
  rcases trace_surjective_fixedField hq hcard hstar hneg1_star with ⟨t, ht⟩
  let f : Fin 3 → V := ![e₀ + a • e₂.1.1, e₁.1, e₀ + t • (e₀ + a • e₂.1.1)]
  have hf00 : h (f 0) (f 0) = 0 := by
    simp only [f, Matrix.cons_val_zero, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, he₀, he₂', h02, h20, mul_zero, add_zero,
      zero_add, mul_one, show starRingEnd K a = star a from rfl]
    rw [mul_comm, ← scalarNorm_def, ha, add_neg_cancel]
  have hf01 : h (f 0) (f 1) = 0 := by simp [f, h01, h21]
  have hf10 : h (f 1) (f 0) = 0 := (hh.eq_zero_comm).mp hf01
  have hf11 : h (f 1) (f 1) = 1 := he₁
  have hf02 : h (f 0) (f 2) = 1 := by
    change h (f 0) (e₀ + t • f 0) = 1
    rw [map_add, map_smulₛₗ, show h (f 0) e₀ = 1 by simp [f, he₀, h20], hf00, smul_zero, add_zero]
  have hf20 : h (f 2) (f 0) = 1 := by rw [← hh.star_apply (f 0) (f 2), hf02, star_one]
  have hf12 : h (f 1) (f 2) = 0 := by
    change h (f 1) (e₀ + t • f 0) = 0
    rw [map_add, map_smulₛₗ, show h (f 1) e₀ = 0 from h10, hf10, smul_zero, add_zero]
  have hf21 : h (f 2) (f 1) = 0 := (hh.eq_zero_comm).mp hf12
  have hf22 : h (f 2) (f 2) = 0 := by
    change h (e₀ + t • f 0) (e₀ + t • f 0) = 0
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, he₀, show h e₀ (f 0) = 1 by simp [f, he₀, h02],
      show h (f 0) e₀ = 1 by simp [f, he₀, h20], hf00, mul_one, mul_zero, add_zero,
      show starRingEnd K t = star t from rfl]; linear_combination ht
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hci (j : Fin 3) : h (∑ i : Fin 3, c i • f i) (f j) = 0 := by rw [hc, map_zero]; rfl
    have hc0 := hci 2; have hc1 := hci 1; have hc2 := hci 0
    simp only [Fin.sum_univ_three, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hf02, hf12, hf22, hf01, hf11, hf21, hf00, hf10, hf20, mul_one, mul_zero,
      add_zero, zero_add] at hc0 hc1 hc2
    intro i; fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  refine ⟨b.equivFun, fun z w => ?_⟩
  have hb (i : Fin 3) : b i = f i := by simp [b]
  conv_lhs => rw [← b.sum_repr z, ← b.sum_repr w]
  simp only [Fin.sum_univ_three, hb, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    map_smulₛₗ, smul_eq_mul, hf00, hf01, hf02, hf10, hf11, hf12, hf20, hf21, hf22, mul_zero,
    mul_one, add_zero, zero_add, splitFiniteForm_apply, Module.Basis.equivFun_apply,
    show ∀ x : K, starRingEnd K x = star x from fun _ => rfl]; ring

end NondegenerateHermitian

section FiniteHermitianUnital

/-- Finite boundary chart evaluation for the split form: `h((x, y, 1), (x, y, 1)) = x + x* + y y*`.
-/
theorem splitFiniteForm_chart_self {ℓ : Type*} [Field ℓ] [StarRing ℓ] (x y : ℓ) :
    splitFiniteForm ℓ ![x, y, 1] ![x, y, 1] = x + star x + y * star y := by
  simp [splitFiniteForm_apply]; ring

/-- The finite projective plane `ℙ(V)` over `𝔽_{q^2}` has `q^4 + q^2 + 1` points. -/
theorem card_projectivization_three {ℓ V : Type*} [Field ℓ] [Fintype ℓ] [AddCommGroup V]
    [Module ℓ V] {q : ℕ} (hcard : Fintype.card ℓ = q ^ 2) (hdim : Module.finrank ℓ V = 3) :
    Nat.card (Projectivization ℓ V) = q ^ 4 + q ^ 2 + 1 := by
  rw [Projectivization.card_of_finrank ℓ V hdim, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.card_eq_fintype_card, hcard]; ring

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- The null boundary `∂_q = {[x] ∈ ℙ(V) : h(x, x) = 0}`. -/
def finiteBoundary (h : V →ₗ[K] V →ₗ⋆[K] K) : Set (Projectivization K V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk K z hz ∧ h z z = 0}

/-- The anisotropic poles `𝒫_q = {[p] ∈ ℙ(V) : h(p, p) ≠ 0}`. -/
def finitePoles (h : V →ₗ[K] V →ₗ⋆[K] K) : Set (Projectivization K V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk K z hz ∧ h z z ≠ 0}

/-- The finite chain `𝒞_p = {[x] ∈ ∂_q : h(x, p) = 0}` associated to a vector `p`. -/
def finiteChain (h : V →ₗ[K] V →ₗ⋆[K] K) (p : V) : Set (Projectivization K V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk K z hz ∧ h z z = 0 ∧ h z p = 0}

/-- The finite chain `𝒞_P` associated to a projective pole `P ∈ ℙ(V)`. -/
def finiteChainOfPole (h : V →ₗ[K] V →ₗ⋆[K] K) (P : Projectivization K V) :
    Set (Projectivization K V) :=
  {x | ∃ (z p : V) (hz : z ≠ 0) (hp : p ≠ 0),
    x = Projectivization.mk K z hz ∧ P = Projectivization.mk K p hp ∧ h z z = 0 ∧ h z p = 0}

/-- The incidence set `{(x, P) ∈ ∂_q × 𝒫_q : x ∈ 𝒞_P}` of boundary points and chains. -/
def finiteIncidences (h : V →ₗ[K] V →ₗ⋆[K] K) : Set (Projectivization K V × Projectivization K V) :=
  {xp | xp.1 ∈ finiteBoundary h ∧ xp.2 ∈ finitePoles h ∧ xp.1 ∈ finiteChainOfPole h xp.2}

private theorem herm_smul_self_eq_zero_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {c : K} (hc : c ≠ 0) (w : V) :
    h (c • w) (c • w) = 0 ↔ h w w = 0 := by
  have hsc : star c ≠ 0 := fun h0 => hc (by rw [← star_star c, h0, star_zero])
  simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul,
    show starRingEnd K c = star c from rfl, mul_eq_zero, hsc, hc, false_or]

theorem mk_mem_finiteBoundary_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {z : V} (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ finiteBoundary h ↔ h z z = 0 := by
  constructor
  · rintro ⟨w, hw, heq, h0⟩
    rcases (Projectivization.mk_eq_mk_iff K z w hz hw).mp heq with ⟨a, ha⟩
    have ha' : (a : K) • w = z := ha; rwa [← ha', herm_smul_self_eq_zero_iff h a.ne_zero w]
  · exact fun h0 => ⟨z, hz, rfl, h0⟩

theorem mk_mem_finitePoles_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {z : V} (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ finitePoles h ↔ h z z ≠ 0 := by
  constructor
  · rintro ⟨w, hw, heq, hne⟩
    rcases (Projectivization.mk_eq_mk_iff K z w hz hw).mp heq with ⟨a, ha⟩
    have ha' : (a : K) • w = z := ha; rwa [← ha', ne_eq, herm_smul_self_eq_zero_iff h a.ne_zero w]
  · exact fun hne => ⟨z, hz, rfl, hne⟩

theorem mk_mem_finiteChain_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {p z : V} (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ finiteChain h p ↔ h z z = 0 ∧ h z p = 0 := by
  constructor
  · rintro ⟨w, hw, heq, h0, hp0⟩
    rcases (Projectivization.mk_eq_mk_iff K z w hz hw).mp heq with ⟨a, ha⟩
    have ha' : (a : K) • w = z := ha; rw [← ha', herm_smul_self_eq_zero_iff h a.ne_zero w]
    exact ⟨h0, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hp0, mul_zero]⟩
  · exact fun ⟨h0, hp0⟩ => ⟨z, hz, rfl, h0, hp0⟩

theorem finiteChainOfPole_mk (h : V →ₗ[K] V →ₗ⋆[K] K) {p : V} (hp : p ≠ 0) :
    finiteChainOfPole h (Projectivization.mk K p hp) = finiteChain h p := by
  ext x; induction x using Projectivization.ind with
  | h z hz =>
    rw [mk_mem_finiteChain_iff]; constructor
    · rintro ⟨w, q, hw, hq, hx, hP, h0, hwq⟩
      rcases (Projectivization.mk_eq_mk_iff K z w hz hw).mp hx with ⟨a, ha⟩
      rcases (Projectivization.mk_eq_mk_iff K p q hp hq).mp hP with ⟨b, hb⟩
      have ha' : (a : K) • w = z := ha; have hb' : (b : K) • q = p := hb
      rw [← ha', herm_smul_self_eq_zero_iff h a.ne_zero w]; refine ⟨h0, ?_⟩
      rw [← hb']; simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, hwq, mul_zero]
    · exact fun ⟨h0, hzp⟩ => ⟨z, p, hz, hp, rfl, rfl, h0, hzp⟩

theorem mk_mem_finiteChainOfPole_mk_iff (h : V →ₗ[K] V →ₗ⋆[K] K) {z p : V} (hz : z ≠ 0)
    (hp : p ≠ 0) :
    Projectivization.mk K z hz ∈ finiteChainOfPole h (Projectivization.mk K p hp) ↔
      h z z = 0 ∧ h z p = 0 := by rw [finiteChainOfPole_mk, mk_mem_finiteChain_iff]

@[simp]
theorem mem_finiteIncidences_iff (h : V →ₗ[K] V →ₗ⋆[K] K)
    (xp : Projectivization K V × Projectivization K V) :
    xp ∈ finiteIncidences h ↔
      xp.1 ∈ finiteBoundary h ∧ xp.2 ∈ finitePoles h ∧ xp.1 ∈ finiteChainOfPole h xp.2 := Iff.rfl

/-- Finite boundary chart equation: `[x, y, 1] ∈ ∂_q ↔ x + star x + y * star y = 0`. -/
theorem splitFiniteForm_chart_null_iff (x y : K) :
    Projectivization.mk K ![x, y, 1] (fun h0 => one_ne_zero (congrFun h0 2)) ∈
      finiteBoundary (splitFiniteForm K) ↔ x + star x + y * star y = 0 := by
  rw [mk_mem_finiteBoundary_iff, splitFiniteForm_chart_self]

private theorem scalarNorm_div (a b : K) : scalarNorm (a / b) = scalarNorm a / scalarNorm b := by
  rw [scalarNorm_def, scalarNorm_def, scalarNorm_def, div_eq_mul_inv, star_mul, star_inv₀,
    div_eq_mul_inv]; ring

/-- Theorem (Finite Hermitian unital), Part 4: any two distinct null points lie on a unique
chain (with unique anisotropic pole `P ∈ 𝒫_q`). -/
theorem existsUnique_finiteChain_through (hdim : Module.finrank K V = 3) {h : V →ₗ[K] V →ₗ⋆[K] K}
    (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h)
    {x y : Projectivization K V} (hx : x ∈ finiteBoundary h) (hy : y ∈ finiteBoundary h)
    (hne : x ≠ y) :
    ∃! P : Projectivization K V,
      P ∈ finitePoles h ∧ x ∈ finiteChainOfPole h P ∧ y ∈ finiteChainOfPole h P := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  rcases hx with ⟨ξ, hξ0, rfl, hξξ⟩; rcases hy with ⟨η, hη0, rfl, hηη⟩
  have hli : LinearIndependent K ![ξ, η] := by
    rw [LinearIndependent.pair_iff]; intro s t hsum
    by_cases hs : s = 0
    · exact ⟨hs, (smul_eq_zero.mp (by rwa [hs, zero_smul, zero_add] at hsum)).resolve_right hη0⟩
    · exfalso; apply hne; rw [Projectivization.mk_eq_mk_iff]
      have ht : t ≠ 0 := fun h0 =>
        hs ((smul_eq_zero.mp (by rwa [h0, zero_smul, add_zero] at hsum)).resolve_right hξ0)
      have hsw : s • ξ = (-t) • η := (eq_neg_of_add_eq_zero_left hsum).trans (neg_smul t η).symm
      refine ⟨Units.mk0 (-(t / s)) (neg_ne_zero.mpr (div_ne_zero ht hs)), ?_⟩
      change (-(t / s)) • η = ξ
      rw [show -(t / s) = s⁻¹ * -t by field_simp [hs], ← smul_smul, ← hsw, inv_smul_smul₀ hs]
  let Φ : V →ₗ[K] (Fin 2 → K) :=
    { toFun := fun z => ![h z ξ, h z η]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hlt_top
    have hlt := Submodule.finrank_lt hlt_top
    have hdim2 : Module.finrank K (Fin 2 → K) = 2 := by simp
    have hex_ab : ∃ ab : K × K, ab ≠ 0 ∧ ∀ z : V, ab.1 * h z ξ + ab.2 * h z η = 0 := by
      by_cases hbot : LinearMap.range Φ = ⊥
      · refine ⟨(1, 0), by simp, fun z => ?_⟩
        have hz : Φ z = 0 := by
          rw [← Submodule.mem_bot (R := K), ← hbot]; exact LinearMap.mem_range_self Φ z
        simpa [Φ] using congrFun hz 0
      · rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨w, hw_mem, hw0⟩
        have hsp : Module.finrank K (Submodule.span K ({w} : Set (Fin 2 → K))) = 1 :=
          finrank_span_singleton hw0
        have hle1 : 1 ≤ Module.finrank K (LinearMap.range Φ) := by
          rw [← hsp]
          exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
        have hspan : Submodule.span K ({w} : Set (Fin 2 → K)) = LinearMap.range Φ :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) (by omega)
        refine ⟨(w 1, -w 0), ?_, fun z => ?_⟩
        · intro hab; apply hw0; ext i; fin_cases i
          · exact neg_eq_zero.mp (congrArg Prod.snd hab)
          · exact congrArg Prod.fst hab
        · rcases Submodule.mem_span_singleton.mp
            (by rw [hspan]; exact LinearMap.mem_range_self Φ z) with ⟨c, hc⟩
          have hc0 : c * w 0 = h z ξ := by simpa [Φ] using congrFun hc 0
          have hc1 : c * w 1 = h z η := by simpa [Φ] using congrFun hc 1
          rw [← hc0, ← hc1]; ring
    rcases hex_ab with ⟨⟨a, b⟩, hab, hvan⟩
    have hzero : ∀ z : V, h z (star a • ξ + star b • η) = 0 := fun z => by
      simp only [map_add, map_smulₛₗ, smul_eq_mul,
        show starRingEnd K (star a) = a from star_star a,
        show starRingEnd K (star b) = b from star_star b]; exact hvan z
    have hpair := LinearIndependent.pair_iff.mp hli (star a) (star b)
      (by simpa using hnd.right hh hzero)
    apply hab; ext <;> [simpa using congrArg star hpair.1; simpa using congrArg star hpair.2]
  have hker_dim : Module.finrank K (LinearMap.ker Φ) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hsurj, finrank_top, hdim, Module.finrank_fin_fun] at hrn; omega
  have hξη : h ξ η ≠ 0 := fun h0 => by
    have hηξ : h η ξ = 0 := (hh.eq_zero_comm).mp h0
    have hξ_ker : ξ ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [Φ, hξξ, h0]
    have hη_ker : η ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [Φ, hηξ, hηη]
    have hle := Submodule.finrank_mono (show Submodule.span K (Set.range ![ξ, η]) ≤ LinearMap.ker Φ
      from Submodule.span_le.mpr (by rintro v ⟨i, rfl⟩; fin_cases i <;> assumption))
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hle; omega
  rcases exists_ne_zero_of_finrank_eq (by omega) hker_dim with ⟨⟨p, hp_ker⟩, hp_sub_ne⟩
  have hp0 : p ≠ 0 := fun h0 => hp_sub_ne (Subtype.ext h0)
  have hpξ : h p ξ = 0 := by simpa [Φ] using congrFun (LinearMap.mem_ker.mp hp_ker) 0
  have hpη : h p η = 0 := by simpa [Φ] using congrFun (LinearMap.mem_ker.mp hp_ker) 1
  have hξp : h ξ p = 0 := (hh.eq_zero_comm).mp hpξ
  have hηp : h η p = 0 := (hh.eq_zero_comm).mp hpη
  have hpp : h p p ≠ 0 := fun hpp0 => by
    have hli3 : LinearIndependent K ![p, ξ, η] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : c 0 • p + c 1 • ξ + c 2 • η = 0 := by simpa [Fin.sum_univ_three] using hc
      have h1 : h (c 0 • p + c 1 • ξ + c 2 • η) ξ = 0 := by rw [hc', map_zero, LinearMap.zero_apply]
      have h2 : h (c 0 • p + c 1 • ξ + c 2 • η) η = 0 := by rw [hc', map_zero, LinearMap.zero_apply]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hpξ, hξξ, hpη, hηη, mul_zero, zero_add, add_zero] at h1 h2
      have hc2 : c 2 = 0 := (mul_eq_zero.mp h1).resolve_right ((hh.eq_zero_comm).not.mpr hξη)
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right hξη
      have hc0 : c 0 = 0 := by
        rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hc'
        exact (smul_eq_zero.mp hc').resolve_right hp0
      intro i; fin_cases i <;> assumption
    have hspan3 : Submodule.span K (Set.range ![p, ξ, η]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli3, Fintype.card_fin, hdim])
    apply hp0; apply hnd p; intro w
    refine Submodule.span_induction (p := fun w _ => h p w = 0) ?_ (by simp)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun c u _ hu => by rw [map_smulₛₗ, hu, smul_zero]) (by rw [hspan3]; trivial)
    rintro v ⟨i, rfl⟩; fin_cases i <;> assumption
  refine ⟨Projectivization.mk K p hp0, ⟨(mk_mem_finitePoles_iff h hp0).mpr hpp,
      (mk_mem_finiteChainOfPole_mk_iff h hξ0 hp0).mpr ⟨hξξ, hξp⟩,
      (mk_mem_finiteChainOfPole_mk_iff h hη0 hp0).mpr ⟨hηη, hηp⟩⟩, ?_⟩
  rintro Q ⟨_, hxQ, hyQ⟩; induction Q using Projectivization.ind with
  | h q hq0 =>
    have hξq := ((mk_mem_finiteChainOfPole_mk_iff h hξ0 hq0).mp hxQ).2
    have hηq := ((mk_mem_finiteChainOfPole_mk_iff h hη0 hq0).mp hyQ).2
    have hq_ker : q ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> exact (hh.eq_zero_comm).mp ‹_›
    have hspan_ker : Submodule.span K ({(⟨p, hp_ker⟩ : LinearMap.ker Φ)} : Set _) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hp_sub_ne, hker_dim])
    rcases Submodule.mem_span_singleton.mp (by rw [hspan_ker]; trivial :
        (⟨q, hq_ker⟩ : LinearMap.ker Φ) ∈
          Submodule.span K ({(⟨p, hp_ker⟩ : LinearMap.ker Φ)} : Set _)) with ⟨c, hc⟩
    have hcp : c • p = q := congrArg Subtype.val hc
    have hc0 : c ≠ 0 := fun h0 => hq0 (by rw [← hcp, h0, zero_smul])
    rw [Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 c hc0, hcp⟩

variable [Fintype K]

private theorem card_finiteBoundary_split {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) :
    Nat.card (finiteBoundary (splitFiniteForm K)) = q ^ 3 + 1 := by
  classical
  let Chart : Set (K × K) := {yx | yx.2 + star yx.2 + yx.1 * star yx.1 = 0}
  have heq_chart : Nat.card Chart = q ^ 3 := by
    have h := card_pair_set_of_fiber_card (S := Chart) (T := Set.univ) (fun _ _ => trivial)
      (c := q) (fun y _ => by
        have hfib : {x : K | (y, x) ∈ Chart} = {x : K | x + star x = -(y * star y)} := by
          ext x; simp [Chart, eq_neg_iff_add_eq_zero]
        rw [hfib]; exact card_trace_fiber hq hcard hstar
          (by rw [star_neg, star_mul, star_star, mul_comm]))
    rw [h, Nat.card_congr (Equiv.Set.univ K), Nat.card_eq_fintype_card, hcard]; ring
  have hchart_ne : ∀ x y : K, (![x, y, 1] : Fin 3 → K) ≠ 0 := fun _ _ h0 =>
    one_ne_zero (congrFun h0 2)
  have hinf_ne : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
  let e : finiteBoundary (splitFiniteForm K) ≃ Unit ⊕ Chart :=
    { toFun := fun P =>
        if hz2 : P.1.rep 2 ≠ 0 then
          Sum.inr ⟨(P.1.rep 1 / P.1.rep 2, P.1.rep 0 / P.1.rep 2), by
            have h0 : splitFiniteForm K P.1.rep P.1.rep = 0 := by
              have hP := P.2; rwa [← Projectivization.mk_rep P.1, mk_mem_finiteBoundary_iff] at hP
            change P.1.rep 0 / P.1.rep 2 + star (P.1.rep 0 / P.1.rep 2) +
                (P.1.rep 1 / P.1.rep 2) * star (P.1.rep 1 / P.1.rep 2) = 0
            rw [← splitFiniteForm_chart_self]
            have hsc : ![P.1.rep 0 / P.1.rep 2, P.1.rep 1 / P.1.rep 2, 1] =
                (P.1.rep 2)⁻¹ • P.1.rep := by
              ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm, (inv_mul_cancel₀ hz2).symm]
            rwa [hsc, herm_smul_self_eq_zero_iff (splitFiniteForm K) (inv_ne_zero hz2) P.1.rep]⟩
        else Sum.inl ()
      invFun := fun s => match s with
        | Sum.inl () => ⟨Projectivization.mk K ![1, 0, 0] hinf_ne,
            by rw [mk_mem_finiteBoundary_iff]; simp⟩
        | Sum.inr yx => ⟨Projectivization.mk K ![yx.1.2, yx.1.1, 1] (hchart_ne yx.1.2 yx.1.1),
            by rw [splitFiniteForm_chart_null_iff]; exact yx.2⟩
      left_inv := fun P => by
        ext; dsimp only; have hz : P.1.rep ≠ 0 := P.1.rep_ne_zero
        split_ifs with hz2
        · conv_rhs => rw [← Projectivization.mk_rep P.1]
          rw [Projectivization.mk_eq_mk_iff]; refine ⟨Units.mk0 (P.1.rep 2)⁻¹ (inv_ne_zero hz2), ?_⟩
          ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm, (inv_mul_cancel₀ hz2).symm]
        · push Not at hz2; conv_rhs => rw [← Projectivization.mk_rep P.1]
          rw [Projectivization.mk_eq_mk_iff]
          have h0 : splitFiniteForm K P.1.rep P.1.rep = 0 := by
            have hP := P.2; rwa [← Projectivization.mk_rep P.1, mk_mem_finiteBoundary_iff] at hP
          rw [splitFiniteForm_apply, hz2, star_zero, mul_zero, zero_mul, zero_add, add_zero] at h0
          have hz1 : P.1.rep 1 = 0 := eq_zero_of_mul_star_eq_zero h0
          have hz0 : P.1.rep 0 ≠ 0 := fun h0' => hz (by ext i; fin_cases i <;> assumption)
          refine ⟨Units.mk0 (P.1.rep 0)⁻¹ (inv_ne_zero hz0), ?_⟩
          ext i; fin_cases i <;> simp [(inv_mul_cancel₀ hz0).symm, hz1, hz2]
      right_inv := by
        rintro (⟨⟩ | ⟨⟨y, x⟩, hxy⟩) <;> dsimp only
        · rcases rep_mk_eq_smul (K := K) ![1, 0, 0] hinf_ne with ⟨a, ha⟩
          simp [show (Projectivization.mk K ![1, 0, 0] hinf_ne).rep 2 = 0 by
            simpa using congrFun ha 2]
        · rcases rep_mk_eq_smul (K := K) ![x, y, 1] (hchart_ne x y) with ⟨a, ha⟩
          simp [show (Projectivization.mk K ![x, y, 1] (hchart_ne x y)).rep 0 = (a : K) * x by
              simpa using congrFun ha 0,
            show (Projectivization.mk K ![x, y, 1] (hchart_ne x y)).rep 1 = (a : K) * y by
              simpa using congrFun ha 1,
            show (Projectivization.mk K ![x, y, 1] (hchart_ne x y)).rep 2 = (a : K) by
              simpa using congrFun ha 2, a.ne_zero] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique, heq_chart, add_comm]

/-- Theorem (Finite Hermitian unital), Part 1: the null boundary `∂_q` has `q^3 + 1` points. -/
theorem card_finiteBoundary {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h) :
    Nat.card (finiteBoundary h) = q ^ 3 + 1 := by
  rcases exists_splitFiniteForm_isometry hq hcard hstar hdim hh hnd with ⟨e, he⟩
  let φ : finiteBoundary h ≃ finiteBoundary (splitFiniteForm K) :=
    { toFun := fun P => ⟨projLinearEquiv e P.1, by
        have hP := P.2; rw [← Projectivization.mk_rep P.1, mk_mem_finiteBoundary_iff] at hP
        rwa [← Projectivization.mk_rep P.1, projLinearEquiv_mk, mk_mem_finiteBoundary_iff, ← he]⟩
      invFun := fun Q => ⟨(projLinearEquiv e).symm Q.1, by
        have hQ := Q.2; rw [← Projectivization.mk_rep Q.1, mk_mem_finiteBoundary_iff] at hQ
        change projLinearEquiv e.symm Q.1 ∈ finiteBoundary h
        rwa [← Projectivization.mk_rep Q.1, projLinearEquiv_mk, mk_mem_finiteBoundary_iff, he,
          e.apply_symm_apply]⟩
      left_inv := fun P => Subtype.ext ((projLinearEquiv e).symm_apply_apply P.1)
      right_inv := fun Q => Subtype.ext ((projLinearEquiv e).apply_symm_apply Q.1) }
  rw [Nat.card_congr φ]; exact card_finiteBoundary_split hq hcard hstar

/-- Theorem (Finite Hermitian unital), Part 2: the anisotropic poles `𝒫_q` have
`q^2 * (q^2 - q + 1)` points. -/
theorem card_finitePoles {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h) :
    Nat.card (finitePoles h) = q ^ 2 * (q ^ 2 - q + 1) := by
  classical
  have := finite_proj_of_finrank hdim; let : Fintype (Projectivization K V) := Fintype.ofFinite _
  have hcomp : finitePoles h = (finiteBoundary h)ᶜ := by
    ext P; induction P using Projectivization.ind with
    | h z hz => rw [Set.mem_compl_iff, mk_mem_finitePoles_iff, mk_mem_finiteBoundary_iff]
  have hsum : Nat.card (finiteBoundary h) + Nat.card (finitePoles h) =
      Nat.card (Projectivization K V) := by
    rw [hcomp, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter (· ∈ finiteBoundary h))
        (Finset.univ.filter (· ∈ (finiteBoundary h)ᶜ)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have huniv : Finset.univ.filter (· ∈ finiteBoundary h) ∪
        Finset.univ.filter (· ∈ (finiteBoundary h)ᶜ) = Finset.univ := by ext x; simp [em]
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  rw [card_finiteBoundary hq hcard hstar hdim hh hnd,
    card_projectivization_three hcard hdim] at hsum
  have halg : q ^ 3 + 1 + q ^ 2 * (q ^ 2 - q + 1) = q ^ 4 + q ^ 2 + 1 := by
    zify [show q ≤ q ^ 2 by nlinarith]; ring
  omega

/-- Theorem (Finite Hermitian unital), Part 3: each chain `𝒞_p` (`h(p, p) ≠ 0`) has
`q + 1` boundary points. -/
theorem card_finiteChain {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h)
    {p : V} (hp : h p p ≠ 0) : Nat.card (finiteChain h p) = q + 1 := by
  classical
  rcases exists_orth_basis_hermOrth hq hcard hstar hdim hh hnd hp with
    ⟨e₁, e₂, he₁_orth, he₂_orth, horth12, hα, hβ, hbasis⟩
  set α := h e₁ e₁; set β := h e₂ e₂
  have hcomb_ne : ∀ r : K, r • e₁ + e₂ ≠ 0 := fun r h0 => by
    have h1 := (hbasis 0 (Submodule.zero_mem _)).unique (y₁ := (0, 0)) (y₂ := (r, 1))
      (by simp) (by simpa using h0.symm)
    exact one_ne_zero (congrArg Prod.snd h1).symm
  have hmem_comb : ∀ r : K, scalarNorm r = -(β / α) →
      Projectivization.mk K (r • e₁ + e₂) (hcomb_ne r) ∈ finiteChain h p := by
    intro r hr; rw [mk_mem_finiteChain_iff]; refine ⟨?_, ?_⟩
    · have hself := diagPlane_self_eq_norm_sum hh horth12 r 1
      rw [one_smul, scalarNorm_one, mul_one] at hself
      rw [hself]; exact (diagPlane_null_norm_fiber hα r).mpr hr
    · rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        (mem_hermOrth_iff h p e₁).mp he₁_orth, (mem_hermOrth_iff h p e₂).mp he₂_orth,
        mul_zero, add_zero]
  have huv_snd_ne : ∀ {z : V}, z ≠ 0 → h z z = 0 →
      ∀ uv : K × K, z = uv.1 • e₁ + uv.2 • e₂ → uv.2 ≠ 0 := by
    intro z hz0 hzz uv huv hv0
    have hself := diagPlane_self_eq_norm_sum hh horth12 uv.1 uv.2
    rw [← huv, hzz, hv0, scalarNorm_zero, mul_zero, add_zero] at hself
    have hu : uv.1 = 0 := eq_zero_of_mul_star_eq_zero (by
      rw [← scalarNorm_def]; exact (mul_eq_zero.mp hself.symm).resolve_left hα)
    exact hz0 (by rw [huv, hu, hv0, zero_smul, zero_smul, add_zero])
  let uvOf (P : finiteChain h p) : K × K :=
    let hP : h P.1.rep P.1.rep = 0 ∧ h P.1.rep p = 0 := by
      have := P.2; rwa [← Projectivization.mk_rep P.1, mk_mem_finiteChain_iff] at this
    Classical.choose (hbasis P.1.rep ((mem_hermOrth_iff h p P.1.rep).mpr hP.2)).exists
  have huvOf_spec (P : finiteChain h p) :
      P.1.rep = (uvOf P).1 • e₁ + (uvOf P).2 • e₂ ∧
        h P.1.rep P.1.rep = 0 ∧ h P.1.rep p = 0 ∧ (uvOf P).2 ≠ 0 := by
    have hP : h P.1.rep P.1.rep = 0 ∧ h P.1.rep p = 0 := by
      have := P.2; rwa [← Projectivization.mk_rep P.1, mk_mem_finiteChain_iff] at this
    have huv :=
      Classical.choose_spec (hbasis P.1.rep ((mem_hermOrth_iff h p P.1.rep).mpr hP.2)).exists
    exact ⟨huv, hP.1, hP.2, huv_snd_ne P.1.rep_ne_zero hP.1 _ huv⟩
  let Fiber : Set K := {r : K | scalarNorm r = -(β / α)}
  let φ : Fiber ≃ finiteChain h p :=
    { toFun := fun r => ⟨Projectivization.mk K (r.1 • e₁ + e₂) (hcomb_ne r.1), hmem_comb r.1 r.2⟩
      invFun := fun P => ⟨(uvOf P).1 / (uvOf P).2, by
        rcases huvOf_spec P with ⟨huv, hzz, _, hv0⟩
        have hself := diagPlane_self_eq_norm_sum hh horth12 (uvOf P).1 (uvOf P).2
        rw [← huv, hzz] at hself
        have hnv : scalarNorm (uvOf P).2 ≠ 0 := fun h0 =>
          hv0 (eq_zero_of_mul_star_eq_zero (by rwa [← scalarNorm_def]))
        have hdiv : α * scalarNorm ((uvOf P).1 / (uvOf P).2) + β = 0 := by
          rw [scalarNorm_div]; field_simp [hnv]; linear_combination -hself
        exact (diagPlane_null_norm_fiber hα _).mp hdiv⟩
      left_inv := fun r => by
        ext
        set P : finiteChain h p :=
          ⟨Projectivization.mk K (r.1 • e₁ + e₂) (hcomb_ne r.1), hmem_comb r.1 r.2⟩
        rcases huvOf_spec P with ⟨huv, _, hzp, _⟩
        rcases rep_mk_eq_smul (K := K) (r.1 • e₁ + e₂) (hcomb_ne r.1) with ⟨a, ha⟩
        have hrep_eq : P.1.rep = ((a : K) * r.1) • e₁ + (a : K) • e₂ := by
          change (Projectivization.mk K (r.1 • e₁ + e₂) (hcomb_ne r.1)).rep = _
          rw [ha, smul_add, smul_smul]
        have huniq := (hbasis P.1.rep ((mem_hermOrth_iff h p P.1.rep).mpr hzp)).unique
          (y₁ := uvOf P) (y₂ := ((a : K) * r.1, (a : K))) huv hrep_eq
        change (uvOf P).1 / (uvOf P).2 = r.1
        rw [congrArg Prod.fst huniq, congrArg Prod.snd huniq, mul_div_cancel_left₀ _ a.ne_zero]
      right_inv := fun P => by
        ext; rcases huvOf_spec P with ⟨huv, _, _, hv0⟩
        change Projectivization.mk K (((uvOf P).1 / (uvOf P).2) • e₁ + e₂) _ = P.1
        rw [← Projectivization.mk_rep P.1, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (uvOf P).2⁻¹ (inv_ne_zero hv0), ?_⟩
        change (uvOf P).2⁻¹ • P.1.rep = ((uvOf P).1 / (uvOf P).2) • e₁ + e₂
        rw [huv, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hv0, one_smul, div_eq_inv_mul] }
  rw [← Nat.card_congr φ]
  have hstar_rhs : star (-(β / α)) = -(β / α) := by
    rw [star_neg, div_eq_mul_inv, star_mul, star_inv₀, hh.self_star e₁, hh.self_star e₂, mul_comm]
  exact card_scalarNorm_fiber hq hcard hstar (neg_ne_zero.mpr (div_ne_zero hβ hα)) hstar_rhs

/-- Chain cardinality stated directly for a projective pole `P ∈ 𝒫_q`. -/
theorem card_finiteChainOfPole {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h)
    {P : Projectivization K V} (hP : P ∈ finitePoles h) :
    Nat.card (finiteChainOfPole h P) = q + 1 := by
  rcases hP with ⟨p, hp, rfl, hpp⟩
  rw [finiteChainOfPole_mk]; exact card_finiteChain hq hcard hstar hdim hh hnd hpp

/-- Theorem (Finite Hermitian unital), Part 5: each boundary point lies on `q^2` chains. -/
theorem card_finiteChains_through {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h)
    {x : Projectivization K V} (hx : x ∈ finiteBoundary h) :
    Nat.card {P : Projectivization K V | P ∈ finitePoles h ∧ x ∈ finiteChainOfPole h P} =
      q ^ 2 := by
  classical
  have := finite_proj_of_finrank hdim; let : Fintype (Projectivization K V) := Fintype.ofFinite _
  let S := Finset.univ.filter fun y : Projectivization K V => y ∈ finiteBoundary h ∧ y ≠ x
  let C := Finset.univ.filter fun P : Projectivization K V =>
    P ∈ finitePoles h ∧ x ∈ finiteChainOfPole h P
  have hS_card : S.card = q ^ 3 := by
    have hB : (Finset.univ.filter (· ∈ finiteBoundary h)).card = q ^ 3 + 1 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_finiteBoundary hq hcard hstar hdim hh hnd
    have hS_eq : S = (Finset.univ.filter (· ∈ finiteBoundary h)).erase x := by
      ext y; simp [S, and_comm]
    rw [hS_eq, Finset.card_erase_of_mem (by simp [hx]), hB]; omega
  let hu := fun (y : Projectivization K V) (hyB : y ∈ finiteBoundary h) (hyx : y ≠ x) =>
    existsUnique_finiteChain_through hdim hh hnd hx hyB hyx.symm
  let f : Projectivization K V → Projectivization K V := fun y =>
    if hy : y ∈ finiteBoundary h ∧ y ≠ x then Classical.choose (hu y hy.1 hy.2).exists else x
  have hf_spec : ∀ y ∈ S, f y ∈ C ∧ y ∈ finiteChainOfPole h (f y) := fun y hy => by
    have hy' := (Finset.mem_filter.mp hy).2
    have hspec := Classical.choose_spec (hu y hy'.1 hy'.2).exists
    have hfy : f y = Classical.choose (hu y hy'.1 hy'.2).exists := by simp only [f]; split_ifs; rfl
    rw [hfy]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1⟩, hspec.2.2⟩
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := C) (fun y hy => (hf_spec y hy).1)
  have hterm : ∀ P ∈ C, (S.filter fun y => f y = P).card = q := fun P hP => by
    have hP' := (Finset.mem_filter.mp hP).2
    have hchain_card : (Finset.univ.filter (· ∈ finiteChainOfPole h P)).card = q + 1 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_finiteChainOfPole hq hcard hstar hdim hh hnd hP'.1
    have hfib_eq : S.filter (fun y => f y = P) =
        (Finset.univ.filter (· ∈ finiteChainOfPole h P)).erase x := by
      ext y; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hyB, hyx⟩, hfy⟩
        have hmem := (hf_spec y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hyx⟩)).2
        rw [hfy] at hmem; exact ⟨hyx, hmem⟩
      · rintro ⟨hyx, hyP⟩
        have hyB : y ∈ finiteBoundary h := by
          rcases hyP with ⟨z, p, hz, hp, rfl, _, h0, _⟩
          exact (mk_mem_finiteBoundary_iff h hz).mpr h0
        refine ⟨⟨hyB, hyx⟩, ?_⟩
        have hfy : f y = Classical.choose (hu y hyB hyx).exists := by
          simp only [f]; exact dite_eq_left_of_eq_true (eq_true ⟨hyB, hyx⟩)
        rw [hfy]; exact (hu y hyB hyx).unique (Classical.choose_spec (hu y hyB hyx).exists)
          ⟨hP'.1, hP'.2, hyP⟩
    rw [hfib_eq, Finset.card_erase_of_mem (by simp [hP'.2]), hchain_card]; omega
  rw [hS_card, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    show q ^ 3 = q ^ 2 * q by ring] at hfib
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.eq_of_mul_eq_mul_right (by omega) hfib.symm

/-- Corollary (Finite incidence double count), counting by anisotropic poles. -/
theorem card_finiteIncidences_by_poles {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h) :
    Nat.card (finiteIncidences h) = q ^ 2 * (q ^ 2 - q + 1) * (q + 1) := by
  have := finite_proj_of_finrank hdim
  let S' : Set (Projectivization K V × Projectivization K V) :=
    {px | (px.2, px.1) ∈ finiteIncidences h}
  have hswap : Nat.card (finiteIncidences h) = Nat.card S' := Nat.card_congr
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2⟩, invFun := fun p => ⟨(p.1.2, p.1.1), p.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [hswap, card_pair_set_of_fiber_card (S := S') (T := finitePoles h) (fun _ hp => hp.2.1)
      (c := q + 1) (fun P hP => ?_), card_finitePoles hq hcard hstar hdim hh hnd]
  have heq : {x : Projectivization K V | (P, x) ∈ S'} = finiteChainOfPole h P := by
    ext x; simp only [Set.mem_ofPred_eq, S', mem_finiteIncidences_iff]
    refine ⟨fun hx => hx.2.2, fun hx => ⟨?_, hP, hx⟩⟩
    rcases hx with ⟨z, p, hz, _, rfl, _, h0, _⟩; exact (mk_mem_finiteBoundary_iff h hz).mpr h0
  rw [heq]; exact card_finiteChainOfPole hq hcard hstar hdim hh hnd hP

/-- Corollary (Finite incidence double count), counting by boundary points. -/
theorem card_finiteIncidences_by_boundary {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card K = q ^ 2)
    (hstar : ∀ a : K, star a = a ^ q) (hdim : Module.finrank K V = 3)
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (hnd : IsNondegenerateHerm h) :
    Nat.card (finiteIncidences h) = (q ^ 3 + 1) * q ^ 2 := by
  have := finite_proj_of_finrank hdim
  rw [card_pair_set_of_fiber_card (S := finiteIncidences h) (T := finiteBoundary h)
      (fun _ hp => hp.1) (c := q ^ 2) (fun x hx => ?_),
    card_finiteBoundary hq hcard hstar hdim hh hnd]
  have heq : {P : Projectivization K V | (x, P) ∈ finiteIncidences h} =
      {P : Projectivization K V | P ∈ finitePoles h ∧ x ∈ finiteChainOfPole h P} := by
    ext P; simp [mem_finiteIncidences_iff, hx]
  rw [heq]; exact card_finiteChains_through hq hcard hstar hdim hh hnd hx

/-- Algebraic factorization underlying the finite incidence double count:
`(q^2 - q + 1)(q + 1) = q^3 + 1`. -/
theorem finite_unital_factorization {q : ℕ} (hq : 1 ≤ q) :
    (q ^ 2 - q + 1) * (q + 1) = q ^ 3 + 1 := by zify [show q ≤ q ^ 2 by nlinarith]; ring

/-- Corollary (Finite incidence double count): `q^2 (q^2 - q + 1)(q + 1) = (q^3 + 1) q^2`. -/
theorem finite_incidence_double_count {q : ℕ} (hq : 1 ≤ q) :
    q ^ 2 * (q ^ 2 - q + 1) * (q + 1) = (q ^ 3 + 1) * q ^ 2 := by
  rw [mul_assoc, finite_unital_factorization hq, mul_comm]

end FiniteHermitianUnital

section OrderTwoModel

/-- Number of nonzero coordinates of a vector `z : Fin 3 → K`. -/
def supportCard {K : Type*} [Zero K] [DecidableEq K] (z : Fin 3 → K) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => z i ≠ 0).card

theorem supportCard_def {K : Type*} [Zero K] [DecidableEq K] (z : Fin 3 → K) :
    supportCard z = (Finset.univ.filter fun i : Fin 3 => z i ≠ 0).card := by rfl

private theorem supportCard_pos_and_le {K : Type*} [Zero K] [DecidableEq K] {z : Fin 3 → K}
    (hz : z ≠ 0) : supportCard z ≠ 0 ∧ supportCard z ≤ 3 := by
  have hle : supportCard z ≤ 3 := by
    rw [supportCard_def]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hne0 : supportCard z ≠ 0 := by
    rw [supportCard_def, Finset.card_ne_zero]; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hz; ext i; by_contra hi
    have hmem : i ∈ Finset.univ.filter fun j : Fin 3 => z j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hemp] at hmem; exact Finset.notMem_empty i hmem
  exact ⟨hne0, hle⟩

variable {K : Type*} [Field K] [Fintype K]

/-- Any four-element field has characteristic two (`1 + 1 = 0`). -/
theorem orderTwo_charTwo (hcard : Fintype.card K = 4) : (1 : K) + 1 = 0 := by
  have h4 : ((4 : ℕ) : K) = 0 := by simpa [hcard] using (FiniteField.cast_card_eq_zero K)
  have h2 : (2 : K) = 0 := mul_self_eq_zero.mp (by calc (2 : K) * 2 = ((4 : ℕ) : K) := by norm_num
    _ = 0 := h4)
  rwa [← one_add_one_eq_two] at h2

variable [StarRing K]

/-- Proposition (Order-two diagonal model), Part 1: over `𝔽_4` with `a* = a^2`, every nonzero
scalar has norm `N(a) = 1`. -/
theorem orderTwo_scalarNorm_eq_one (hcard : Fintype.card K = 4) (hstar : ∀ a : K, star a = a ^ 2)
    {a : K} (ha : a ≠ 0) : scalarNorm a = 1 := by
  classical
  have hcard_u : Fintype.card Kˣ = 3 := by rw [Fintype.card_units, hcard]
  have hpow : (Units.mk0 a ha) ^ 3 = 1 := by rw [← hcard_u]; exact pow_card_eq_one
  have ha3 : a ^ 3 = 1 := congrArg Units.val hpow
  rw [scalarNorm_def, hstar a]; calc a * a ^ 2 = a ^ 3 := by ring
    _ = 1 := ha3

/-- Over `𝔽_4`, `diagHermForm K z z` equals the support cardinality of `z` reduced mod `2`. -/
theorem orderTwo_diagHermForm_self_eq_supportCard [DecidableEq K] (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) (z : Fin 3 → K) :
    diagHermForm K z z = (supportCard z : K) := by
  have hterm (i : Fin 3) : z i * star (z i) = if z i ≠ 0 then (1 : K) else 0 := by
    by_cases hi : z i = 0
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [← scalarNorm_def]; exact orderTwo_scalarNorm_eq_one hcard hstar hi
  rw [diagHermForm_apply, hterm 0, hterm 1, hterm 2, supportCard_def, Finset.card_filter,
    Nat.cast_sum, Fin.sum_univ_three]; simp [Nat.cast_ite]

/-- Proposition (Order-two diagonal model), Part 2: a nonzero vector in `𝔽_4³` is isotropic
for the diagonal form iff it has exactly two nonzero coordinates. -/
theorem orderTwo_isotropic_iff_supportCard_eq_two [DecidableEq K] (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) {z : Fin 3 → K} (hz : z ≠ 0) :
    diagHermForm K z z = 0 ↔ supportCard z = 2 := by
  rw [orderTwo_diagHermForm_self_eq_supportCard hcard hstar z]
  rcases supportCard_pos_and_le hz with ⟨hne0, hle⟩
  have h2 : (2 : K) = 0 := by rw [← one_add_one_eq_two]; exact orderTwo_charTwo hcard
  have h3 : (3 : K) = 1 := by calc (3 : K) = (2 : K) + 1 := by norm_num
    _ = 1 := by rw [h2, zero_add]
  have hcases : supportCard z = 1 ∨ supportCard z = 2 ∨ supportCard z = 3 := by omega
  rcases hcases with h | h | h <;> simp [h, h2, h3]

/-- Proposition (Order-two diagonal model), Part 3: a nonzero vector in `𝔽_4³` is anisotropic
for the diagonal form iff it has one or three nonzero coordinates. -/
theorem orderTwo_anisotropic_iff_supportCard_eq_one_or_three [DecidableEq K]
    (hcard : Fintype.card K = 4) (hstar : ∀ a : K, star a = a ^ 2) {z : Fin 3 → K} (hz : z ≠ 0) :
    diagHermForm K z z ≠ 0 ↔ supportCard z = 1 ∨ supportCard z = 3 := by
  rw [ne_eq, orderTwo_isotropic_iff_supportCard_eq_two hcard hstar hz]
  rcases supportCard_pos_and_le hz with ⟨hne0, hle⟩; omega

/-- Corollary (Order-two counts), Part 1: the null-boundary quotient over `𝔽_4` has `9` points. -/
theorem orderTwo_card_finiteBoundary (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) : Nat.card (finiteBoundary (diagHermForm K)) = 9 := by
  simpa using card_finiteBoundary (q := 2) (by omega) (by simpa using hcard) hstar
    (Module.finrank_fin_fun K) (isHermitianForm_diagHermForm K)
    (isNondegenerateHerm_diagHermForm K)

/-- Corollary (Order-two counts), Part 2: the anisotropic-pole quotient over `𝔽_4` has `12` points.
-/
theorem orderTwo_card_finitePoles (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) : Nat.card (finitePoles (diagHermForm K)) = 12 := by
  simpa using card_finitePoles (q := 2) (by omega) (by simpa using hcard) hstar
    (Module.finrank_fin_fun K) (isHermitianForm_diagHermForm K)
    (isNondegenerateHerm_diagHermForm K)

/-- Corollary (Order-two counts), Part 3: there are `27` nonzero isotropic representatives in
`𝔽_4³`. -/
theorem orderTwo_card_isotropic_vectors (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) :
    Nat.card {z : Fin 3 → K | z ≠ 0 ∧ diagHermForm K z z = 0} = 27 := by
  have h := card_vector_cone_of_proj (K := K) (V := Fin 3 → K) (fun z => diagHermForm K z z = 0)
    (fun c v hc => herm_smul_self_eq_zero_iff (diagHermForm K) hc v)
  rw [h, hcard]; have hb := orderTwo_card_finiteBoundary hcard hstar
  change Nat.card (finiteBoundary (diagHermForm K)) * (4 - 1) = 27; rw [hb]

/-- Corollary (Order-two counts), Part 4: there are `36` anisotropic representatives in `𝔽_4³`. -/
theorem orderTwo_card_anisotropic_vectors (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) :
    Nat.card {z : Fin 3 → K | diagHermForm K z z ≠ 0} = 36 := by
  have heq : {z : Fin 3 → K | diagHermForm K z z ≠ 0} =
      {z : Fin 3 → K | z ≠ 0 ∧ diagHermForm K z z ≠ 0} := by
    ext z; simp only [Set.mem_ofPred_eq, iff_and_self]; intro hne h0; subst h0; simp at hne
  rw [heq]; have h := card_vector_cone_of_proj (K := K) (V := Fin 3 → K)
    (fun z => diagHermForm K z z ≠ 0)
    (fun c v hc => not_congr (herm_smul_self_eq_zero_iff (diagHermForm K) hc v))
  rw [h, hcard]; have hp := orderTwo_card_finitePoles hcard hstar
  change Nat.card (finitePoles (diagHermForm K)) * (4 - 1) = 36; rw [hp]

end OrderTwoModel

end

end Papers.arxiv_2606_26129
