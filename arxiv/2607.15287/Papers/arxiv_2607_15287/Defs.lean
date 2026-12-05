module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant, Neda Moradi,
   Mehrdad Nasernejad, "Linear representation of groups associated to graphs", arXiv:2607.15287,
   https://arxiv.org/abs/2607.15287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RepresentationTheory.Character
public import TauCeti.Combinatorics.Graph.Isomorphism
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import PaperLib.Combinatorics.Graph.Degree

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Trace

/-!
# Basic definitions, dual group isomorphism, and graph representations

This module formalizes the foundational objects from Sections 2–4 and the basic graph-character
and `m`-graph constructions from Sections 6–7 of
*Linear representation of groups associated to graphs* (`arXiv:2607.15287`).

## Main declarations

- `AlgBar`, `charP_algBar`, `natCast_eq_iff_modEq_algBar`, `intCast_eq_iff_modEq_algBar`:
  the algebraic closure $\overline{\mathbb{F}}_p$ and its characteristic-$p$ arithmetic.
- `EdgeGroup`, `edgeGen`, `edgeSupport`, `DualGroup`, `dualChar`, `dualEquiv`:
  the elementary abelian 2-group $\mathbb{E} = \mathbb{F}_2[E]$ and the explicit dual isomorphism
  $\psi_E : \mathbb{E} \xrightarrow{\sim} X(\mathbb{E})$ (Proposition 2.1).
- `edgeInducedSubgraph`, `gamma`, `graphRep`, `GroupAlgebra`, `GraphModule`:
  the edge-induced subgraph $\Gamma(a)$, incidence map $\gamma$, character $\chi_{\gamma(x)}$,
  representation $\rho_\Gamma$, and group-algebra module $\mathbb{V}(\Gamma)$ (Sections 3–4).
- `graphChar`, `signature`, `thinness`, `graphChar_eq_signature_add_thinness`:
  the character $\chi_\rho$, signature $s_\rho$, and thinness $t$ (Section 7).
- `IsMGraph`, `MGraphIso`, `copyToMGraph`, `mGamma`, `mGraphRep`, `mGraphChar`:
  `m`-graphs, `m`-isomorphisms, and representations of the common group $\mathbb{E}_m$
  (Section 6.1–6.3).

## Source correspondence

- Section 2.1–2.3 and Proposition 2.1 (`18-6-2026-linearRepresentationJA.tex`: L203–336).
- Section 3, Equations `\ref{gamma}`, `\ref{carac}`, `\ref{ki}`, `\ref{rho}` (L343–411).
- Section 4 (L416–430).
- Section 6.1–6.3 (L551–619) and Section 7 Equations (724)–(745) (L718–745).

## Formalization Notes

None in this module (Section 7 prose at L731 writes `(-1)^{deg_\emptyset(x)} = 0` in contrast to
`(-1)^{deg_\emptyset(x)} = 1` at L796; mathematically `(-1)^0 = 1` is used throughout).
-/

public section

namespace Papers.arxiv_2607_15287

open scoped MonoidAlgebra Graph

/-! ### Algebraic closure of $\mathbb{F}_p$ -/

section Field

/-- The algebraic closure $\overline{\mathbb{F}}_p$ of the prime field $\mathbb{F}_p$. -/
abbrev AlgBar (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

/-- The algebraic closure $\overline{\mathbb{F}}_p$ has characteristic $p$. -/
theorem charP_algBar (p : ℕ) [Fact p.Prime] : CharP (AlgBar p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (AlgBar p)) p hp

/-- In $\overline{\mathbb{F}}_p$ for an odd prime $p$, `2 ≠ 0`. -/
theorem two_ne_zero_algBar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : AlgBar p) ≠ 0 := by
  have hchar : CharP (AlgBar p) p := charP_algBar p
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgBar p) p 2).mp (by simpa using h)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd)

/-- In $\overline{\mathbb{F}}_p$ for an odd prime $p$, `-1 ≠ 1`. -/
theorem neg_one_ne_one_algBar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (-1 : AlgBar p) ≠ 1 := by
  intro h
  have h2 : (2 : AlgBar p) = 0 := by
    have h11 : (1 : AlgBar p) + 1 = 0 := by
      calc (1 : AlgBar p) + 1 = (-1 : AlgBar p) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using h11
  exact two_ne_zero_algBar hp h2

/-- Natural-number casts coincide in $\overline{\mathbb{F}}_p$ iff they are congruent modulo $p$. -/
theorem natCast_eq_iff_modEq_algBar {p : ℕ} [Fact p.Prime] {a b : ℕ} :
    (a : AlgBar p) = (b : AlgBar p) ↔ a ≡ b [MOD p] := by
  have hinj := (algebraMap (ZMod p) (AlgBar p)).injective
  have hcast : ∀ n : ℕ, (n : AlgBar p) = algebraMap (ZMod p) (AlgBar p) (n : ZMod p) :=
    fun n ↦ (map_natCast (algebraMap (ZMod p) (AlgBar p)) n).symm
  rw [hcast a, hcast b, hinj.eq_iff, ZMod.natCast_eq_natCast_iff]

/-- Integer casts coincide in $\overline{\mathbb{F}}_p$ iff they are congruent modulo $p$. -/
theorem intCast_eq_iff_modEq_algBar {p : ℕ} [Fact p.Prime] {a b : ℤ} :
    (a : AlgBar p) = (b : AlgBar p) ↔ a ≡ b [ZMOD p] := by
  have hinj := (algebraMap (ZMod p) (AlgBar p)).injective
  have hcast : ∀ n : ℤ, (n : AlgBar p) = algebraMap (ZMod p) (AlgBar p) (n : ZMod p) :=
    fun n ↦ (map_intCast (algebraMap (ZMod p) (AlgBar p)) n).symm
  rw [hcast a, hcast b, hinj.eq_iff, ZMod.intCast_eq_intCast_iff]

/-- The group algebra $\overline{\mathbb{F}}_p[G]$ has characteristic $p$. -/
theorem charP_monoidAlgebra_algBar (p : ℕ) [Fact p.Prime] (G : Type*) [Monoid G] :
    CharP (MonoidAlgebra (AlgBar p) G) p := by
  have : CharP (AlgBar p) p := charP_algBar p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact CharP.of_ringHom_of_ne_zero (algebraMap (AlgBar p) (MonoidAlgebra (AlgBar p) G)) p hp

end Field

/-! ### Edge group $\mathbb{E} = \mathbb{F}_2[E]$ and dual isomorphism (Proposition 2.1) -/

section EdgeGroup

/-- The elementary abelian 2-group $\mathbb{E} = \mathbb{F}_2[E]$ written multiplicatively so it
plugs directly into `Mathlib`'s `Representation` and `MonoidAlgebra` APIs. -/
abbrev EdgeGroup (E : Type*) : Type _ := Multiplicative (E →₀ ZMod 2)

/-- The canonical generator of `EdgeGroup E` corresponding to an edge `e : E`. -/
noncomputable def edgeGen {E : Type*} (e : E) : EdgeGroup E :=
  Multiplicative.ofAdd (Finsupp.single e (1 : ZMod 2))

/-- The support $\sigma(a) \subseteq E$ of an element `a : EdgeGroup E`. -/
def edgeSupport {E : Type*} (a : EdgeGroup E) : Finset E :=
  (Multiplicative.toAdd a).support

/-- The $\mathbb{F}_2$-coordinate $a_e$ of `a : EdgeGroup E` at `e : E`. -/
def edgeCoeff {E : Type*} (a : EdgeGroup E) (e : E) : ZMod 2 :=
  (Multiplicative.toAdd a) e

lemma edgeGen_def {E : Type*} (e : E) :
    edgeGen e = Multiplicative.ofAdd (Finsupp.single e (1 : ZMod 2)) := by
  rfl

lemma edgeSupport_def {E : Type*} (a : EdgeGroup E) :
    edgeSupport a = (Multiplicative.toAdd a).support := by
  rfl

lemma edgeCoeff_def {E : Type*} (a : EdgeGroup E) (e : E) :
    edgeCoeff a e = (Multiplicative.toAdd a) e := by
  rfl

@[simp]
lemma edgeCoeff_one {E : Type*} (e : E) : edgeCoeff (1 : EdgeGroup E) e = 0 := by
  simp [edgeCoeff]

@[simp]
lemma edgeCoeff_mul {E : Type*} (a b : EdgeGroup E) (e : E) :
    edgeCoeff (a * b) e = edgeCoeff a e + edgeCoeff b e := by
  simp [edgeCoeff]

@[simp]
lemma edgeCoeff_edgeGen {E : Type*} [DecidableEq E] (e e' : E) :
    edgeCoeff (edgeGen e) e' = if e = e' then 1 else 0 := by
  simp [edgeCoeff, edgeGen, Finsupp.single_apply]

@[simp]
lemma edgeCoeff_edgeGen_self {E : Type*} (e : E) : edgeCoeff (edgeGen e) e = 1 := by
  simp [edgeCoeff, edgeGen]

@[simp]
lemma edgeCoeff_edgeGen_of_ne {E : Type*} {e e' : E} (h : e ≠ e') :
    edgeCoeff (edgeGen e) e' = 0 := by
  classical
  simp [edgeCoeff_edgeGen, h]

lemma mem_edgeSupport_iff {E : Type*} {a : EdgeGroup E} {e : E} :
    e ∈ edgeSupport a ↔ edgeCoeff a e ≠ 0 :=
  Finsupp.mem_support_iff

lemma edgeCoeff_eq_one_iff_mem_edgeSupport {E : Type*} {a : EdgeGroup E} {e : E} :
    edgeCoeff a e = 1 ↔ e ∈ edgeSupport a := by
  rw [mem_edgeSupport_iff]
  refine ⟨fun h ↦ h ▸ one_ne_zero, fun h ↦ ?_⟩
  generalize edgeCoeff a e = x at h ⊢
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma edgeCoeff_eq_zero_iff_notMem_edgeSupport {E : Type*} {a : EdgeGroup E} {e : E} :
    edgeCoeff a e = 0 ↔ e ∉ edgeSupport a := by
  simp [mem_edgeSupport_iff]

@[simp]
lemma edgeSupport_one {E : Type*} : edgeSupport (1 : EdgeGroup E) = ∅ := by
  simp [edgeSupport]

@[simp]
lemma edgeSupport_edgeGen {E : Type*} (e : E) : edgeSupport (edgeGen e) = {e} := by
  ext e'
  classical
  simp [mem_edgeSupport_iff, edgeCoeff_edgeGen, eq_comm]

lemma edgeGroup_ext {E : Type*} {a b : EdgeGroup E} (h : ∀ e, edgeCoeff a e = edgeCoeff b e) :
    a = b := by
  apply Multiplicative.toAdd.injective
  ext e
  exact h e

lemma edgeGroup_ext_support {E : Type*} {a b : EdgeGroup E}
    (h : edgeSupport a = edgeSupport b) : a = b := by
  refine edgeGroup_ext fun e ↦ ?_
  by_cases he : e ∈ edgeSupport a
  · have hb : e ∈ edgeSupport b := h ▸ he
    rw [edgeCoeff_eq_one_iff_mem_edgeSupport.mpr he,
      edgeCoeff_eq_one_iff_mem_edgeSupport.mpr hb]
  · have hb : e ∉ edgeSupport b := h ▸ he
    rw [edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr he,
      edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr hb]

@[simp]
lemma edgeGroup_mul_self {E : Type*} (a : EdgeGroup E) : a * a = 1 := by
  refine edgeGroup_ext fun e ↦ ?_
  rw [edgeCoeff_mul, edgeCoeff_one]
  generalize edgeCoeff a e = x
  fin_cases x <;> decide

lemma edgeGen_mul_self {E : Type*} (e : E) : edgeGen e * edgeGen e = 1 :=
  edgeGroup_mul_self _

@[simp]
lemma edgeGroup_inv {E : Type*} (a : EdgeGroup E) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (edgeGroup_mul_self a)

lemma edgeGen_injective {E : Type*} : Function.Injective (@edgeGen E) := by
  intro e₁ e₂ h
  have hsupp := congrArg edgeSupport h
  simp only [edgeSupport_edgeGen, Finset.singleton_inj] at hsupp
  exact hsupp

@[simp]
lemma edgeGen_ne_one {E : Type*} (e : E) : edgeGen e ≠ 1 := by
  intro h
  have h1 := congrArg (fun a ↦ edgeCoeff a e) h
  simp at h1

private lemma edgeCoeff_prod_edgeGen {E : Type*} [DecidableEq E] (s : Finset E) (e' : E) :
    edgeCoeff (∏ e ∈ s, edgeGen e) e' = if e' ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, edgeCoeff_mul, ih, edgeCoeff_edgeGen]
    by_cases hxe : x = e'
    · subst hxe
      simp [hxs]
    · simp [hxe, Ne.symm hxe]

@[simp]
lemma edgeSupport_prod_edgeGen {E : Type*} (s : Finset E) :
    edgeSupport (∏ e ∈ s, edgeGen e) = s := by
  classical
  ext e'
  rw [mem_edgeSupport_iff, edgeCoeff_prod_edgeGen]
  split_ifs with h <;> simp [h]

/-- Every element of `EdgeGroup E` is the product of the generators in its support. -/
theorem edgeGroup_eq_prod_edgeSupport {E : Type*} (a : EdgeGroup E) :
    a = ∏ e ∈ edgeSupport a, edgeGen e := by
  refine edgeGroup_ext_support ?_
  rw [edgeSupport_prod_edgeGen]

/-- Two homomorphisms out of `EdgeGroup E` agree iff they agree on all generators `edgeGen e`. -/
theorem edgeGroup_hom_ext {E M : Type*} [Monoid M] {f g : EdgeGroup E →* M}
    (h : ∀ e : E, f (edgeGen e) = g (edgeGen e)) : f = g := by
  apply DFunLike.ext
  intro a
  rw [edgeGroup_eq_prod_edgeSupport a]
  classical
  induction edgeSupport a using Finset.induction_on with
  | empty => simp
  | insert e s hes ih =>
    rw [Finset.prod_insert hes, map_mul, map_mul, h e, ih]

/-- Transport of `EdgeGroup` along a bijection of edge sets. -/
noncomputable def edgeGroupCongr {E E' : Type*} (φ : E ≃ E') : EdgeGroup E ≃* EdgeGroup E' :=
  AddEquiv.toMultiplicative (Finsupp.domCongr φ)

@[simp]
lemma edgeGroupCongr_apply_edgeGen {E E' : Type*} (φ : E ≃ E') (e : E) :
    edgeGroupCongr φ (edgeGen e) = edgeGen (φ e) := by
  apply Multiplicative.toAdd.injective
  change (Finsupp.domCongr φ) (Finsupp.single e 1) = Finsupp.single (φ e) 1
  ext e'
  simp [Finsupp.domCongr_apply]

@[simp]
lemma edgeGroupCongr_symm_apply_edgeGen {E E' : Type*} (φ : E ≃ E') (e' : E') :
    (edgeGroupCongr φ).symm (edgeGen e') = edgeGen (φ.symm e') := by
  apply (edgeGroupCongr φ).injective
  simp

@[simp]
lemma edgeCoeff_edgeGroupCongr {E E' : Type*} (φ : E ≃ E') (a : EdgeGroup E) (e' : E') :
    edgeCoeff (edgeGroupCongr φ a) e' = edgeCoeff a (φ.symm e') := by
  change (Finsupp.domCongr φ (Multiplicative.toAdd a)) e' = _
  simp [Finsupp.domCongr_apply, edgeCoeff]

@[simp]
lemma mem_edgeSupport_edgeGroupCongr {E E' : Type*} (φ : E ≃ E') (a : EdgeGroup E) (e' : E') :
    e' ∈ edgeSupport (edgeGroupCongr φ a) ↔ φ.symm e' ∈ edgeSupport a := by
  simp [mem_edgeSupport_iff]

/-- If `E` is finite, then `EdgeGroup E` is finite. -/
theorem finite_edgeGroup (E : Type*) [Finite E] : Finite (EdgeGroup E) := by
  have : Fintype E := Fintype.ofFinite E
  exact Finite.of_equiv (E → ZMod 2)
    (Finsupp.equivFunOnFinite.symm.trans Multiplicative.ofAdd)

/-- The cardinality of $\mathbb{E} = \mathbb{F}_2[E]$ is $2^{|E|}$. -/
theorem natCard_edgeGroup (E : Type*) [Finite E] :
    Nat.card (EdgeGroup E) = 2 ^ Nat.card E := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have heq : EdgeGroup E ≃ (E → ZMod 2) :=
    Multiplicative.toAdd.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Nat.card_eq_fintype_card]

/-- For an odd prime $p$ and finite $E$, $|\mathbb{E}| = 2^{|E|}$ is invertible in
$\overline{\mathbb{F}}_p$. -/
@[instance_reducible]
noncomputable def invertible_natCard_edgeGroup {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Type*) [Finite E] : Invertible (Nat.card (EdgeGroup E) : AlgBar p) := by
  apply invertibleOfNonzero
  rw [natCard_edgeGroup, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero _ (two_ne_zero_algBar hp)

/-- The dual group $X(\mathbb{E}) = \mathrm{Hom}(\mathbb{E}, \{\pm 1\})$ modeled via `ℤˣ`. -/
abbrev DualGroup (E : Type*) : Type _ := EdgeGroup E →* ℤˣ

/-- Evaluation of a dual character $\chi \in X(\mathbb{E})$ in $\overline{\mathbb{F}}_p$. -/
noncomputable def evalChar (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E) (a : EdgeGroup E) :
    AlgBar p :=
  ((χ a : ℤ) : AlgBar p)

lemma evalChar_def (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E) (a : EdgeGroup E) :
    evalChar p χ a = ((χ a : ℤ) : AlgBar p) := by
  rfl

@[simp]
lemma evalChar_one (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E) :
    evalChar p χ 1 = 1 := by
  simp [evalChar]

@[simp]
lemma evalChar_mul (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E) (a b : EdgeGroup E) :
    evalChar p χ (a * b) = evalChar p χ a * evalChar p χ b := by
  simp [evalChar]

@[simp]
lemma evalChar_sq (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E) (a : EdgeGroup E) :
    evalChar p χ a * evalChar p χ a = 1 := by
  rw [← evalChar_mul, edgeGroup_mul_self, evalChar_one]

lemma evalChar_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] {E : Type*} (χ : DualGroup E)
    (a : EdgeGroup E) : evalChar p χ a = 1 ∨ evalChar p χ a = -1 := by
  rcases Int.units_eq_one_or (χ a) with h | h <;> simp [evalChar, h]

/-- For an odd prime $p$, distinct dual characters have distinct $\overline{\mathbb{F}}_p$-valued
evaluations. -/
theorem evalChar_injective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {E : Type*} :
    Function.Injective (fun χ : DualGroup E ↦ evalChar p χ) := by
  intro χ₁ χ₂ h
  apply DFunLike.ext
  intro a
  have ha : evalChar p χ₁ a = evalChar p χ₂ a := congrFun h a
  rcases Int.units_eq_one_or (χ₁ a) with h1 | h1 <;>
    rcases Int.units_eq_one_or (χ₂ a) with h2 | h2
  · simp [h1, h2]
  · exfalso
    rw [evalChar, evalChar, h1, h2] at ha
    exact neg_one_ne_one_algBar hp (by simpa using ha.symm)
  · exfalso
    rw [evalChar, evalChar, h1, h2] at ha
    exact neg_one_ne_one_algBar hp (by simpa using ha)
  · simp [h1, h2]

/-- The additive-to-multiplicative sign map `ZMod 2 →+ Additive ℤˣ` sending `0 ↦ 1`, `1 ↦ -1`. -/
private def zmod2ToSign : ZMod 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (if x = 0 then (1 : ℤˣ) else -1)
  map_zero' := rfl
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> decide

/-- The character $\chi_a = \psi_E(a) \in X(\mathbb{E})$ associated to `a : EdgeGroup E`, defined on
generators by $\chi_a(e) = (-1)^{a_e}$ (Proposition 2.1(i)). -/
noncomputable def dualChar {E : Type*} (a : EdgeGroup E) : DualGroup E := by
  classical
  let f : (E →₀ ZMod 2) →+ Additive ℤˣ :=
    Finsupp.liftAddHom fun e : E ↦ if e ∈ edgeSupport a then zmod2ToSign else 0
  exact
    { toFun := fun u ↦ Additive.toMul (f (Multiplicative.toAdd u))
      map_one' := by simp
      map_mul' := fun u v ↦ by simp }

@[simp]
lemma dualChar_apply_edgeGen {E : Type*} [DecidableEq E] (a : EdgeGroup E) (e : E) :
    dualChar a (edgeGen e) = if e ∈ edgeSupport a then (-1 : ℤˣ) else 1 := by
  simp only [dualChar, edgeGen, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Finsupp.liftAddHom_apply_single]
  by_cases he : e ∈ edgeSupport a
  · simp only [he, ↓reduceIte]
    rfl
  · simp [he]

/-- Formula (393): $\chi_a(u) = (-1)^{|\sigma(u) \cap \sigma(a)|}$. -/
theorem dualChar_apply_eq_neg_one_pow_inter {E : Type*} [DecidableEq E] (a u : EdgeGroup E) :
    dualChar a u = (-1 : ℤˣ) ^ (edgeSupport u ∩ edgeSupport a).card := by
  conv_lhs => rw [edgeGroup_eq_prod_edgeSupport u]
  rw [map_prod]
  trans ∏ e ∈ edgeSupport u, if e ∈ edgeSupport a then (-1 : ℤˣ) else 1
  · exact Finset.prod_congr rfl fun e _ ↦ dualChar_apply_edgeGen a e
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1

/-- Evaluation of $\chi_a(u)$ in $\overline{\mathbb{F}}_p$: $(-1)^{|\sigma(u) \cap \sigma(a)|}$. -/
theorem evalChar_dualChar_eq_neg_one_pow_inter (p : ℕ) [Fact p.Prime] {E : Type*} [DecidableEq E]
    (a u : EdgeGroup E) :
    evalChar p (dualChar a) u = (-1 : AlgBar p) ^ (edgeSupport u ∩ edgeSupport a).card := by
  rw [evalChar, dualChar_apply_eq_neg_one_pow_inter]
  simp

lemma dualChar_one {E : Type*} : dualChar (1 : EdgeGroup E) = 1 := by
  classical
  refine edgeGroup_hom_ext fun e ↦ ?_
  simp

lemma dualChar_mul {E : Type*} (a b : EdgeGroup E) :
    dualChar (a * b) = dualChar a * dualChar b := by
  classical
  refine edgeGroup_hom_ext fun e ↦ ?_
  simp only [MonoidHom.mul_apply, dualChar_apply_edgeGen]
  by_cases ha : e ∈ edgeSupport a <;> by_cases hb : e ∈ edgeSupport b
  · have hab : e ∉ edgeSupport (a * b) := by
      rw [mem_edgeSupport_iff, edgeCoeff_mul,
        edgeCoeff_eq_one_iff_mem_edgeSupport.mpr ha,
        edgeCoeff_eq_one_iff_mem_edgeSupport.mpr hb]
      decide
    simp [ha, hb, hab]
  · have hab : e ∈ edgeSupport (a * b) := by
      rw [mem_edgeSupport_iff, edgeCoeff_mul,
        edgeCoeff_eq_one_iff_mem_edgeSupport.mpr ha,
        edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr hb]
      decide
    simp [ha, hb, hab]
  · have hab : e ∈ edgeSupport (a * b) := by
      rw [mem_edgeSupport_iff, edgeCoeff_mul,
        edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr ha,
        edgeCoeff_eq_one_iff_mem_edgeSupport.mpr hb]
      decide
    simp [ha, hb, hab]
  · have hab : e ∉ edgeSupport (a * b) := by
      rw [mem_edgeSupport_iff, edgeCoeff_mul,
        edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr ha,
        edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr hb]
      decide
    simp [ha, hb, hab]

lemma dualChar_symm {E : Type*} (a u : EdgeGroup E) : dualChar a u = dualChar u a := by
  classical
  rw [dualChar_apply_eq_neg_one_pow_inter, dualChar_apply_eq_neg_one_pow_inter, Finset.inter_comm]

lemma dualChar_injective {E : Type*} : Function.Injective (@dualChar E) := by
  classical
  intro a b h
  refine edgeGroup_ext_support ?_
  ext e
  have he := congrArg (fun χ : DualGroup E ↦ χ (edgeGen e)) h
  simp only [dualChar_apply_edgeGen] at he
  by_cases ha : e ∈ edgeSupport a <;> by_cases hb : e ∈ edgeSupport b <;>
    simp_all

/-- **Proposition 2.1 (i)–(ii)**: The explicit isomorphism $\psi_E : \mathbb{E} \xrightarrow{\sim}
X(\mathbb{E})$ sending $a \mapsto \chi_a$ with explicit inverse
$\psi_E^{-1}(\chi) = \bigoplus_{\chi(e) = -1} e$. -/
noncomputable def dualEquiv (E : Type*) [Finite E] : EdgeGroup E ≃* DualGroup E := by
  classical
  let : Fintype E := Fintype.ofFinite E
  refine
    { toFun := dualChar
      invFun := fun χ ↦ ∏ e ∈ Finset.univ.filter (fun e : E ↦ χ (edgeGen e) = -1), edgeGen e
      map_mul' := dualChar_mul
      left_inv := fun a ↦ ?_
      right_inv := fun χ ↦ ?_ }
  · dsimp only
    have hfilt : Finset.univ.filter (fun e : E ↦ dualChar a (edgeGen e) = -1) = edgeSupport a := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualChar_apply_edgeGen]
      split_ifs with he
      · simp [he]
      · simp [he]
    rw [hfilt, ← edgeGroup_eq_prod_edgeSupport]
  · refine edgeGroup_hom_ext fun e ↦ ?_
    dsimp only
    rw [dualChar_apply_edgeGen, edgeSupport_prod_edgeGen]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (χ (edgeGen e)) with h | h <;> simp [h]

@[simp]
lemma dualEquiv_apply {E : Type*} [Finite E] (a : EdgeGroup E) :
    dualEquiv E a = dualChar a := by
  rfl

lemma dualEquiv_symm_mem_edgeSupport_iff {E : Type*} [Finite E] (χ : DualGroup E) (e : E) :
    e ∈ edgeSupport ((dualEquiv E).symm χ) ↔ χ (edgeGen e) = -1 := by
  classical
  have h := congrArg (fun f : DualGroup E ↦ f (edgeGen e)) ((dualEquiv E).apply_symm_apply χ)
  rw [dualEquiv_apply, dualChar_apply_edgeGen] at h
  by_cases he : e ∈ edgeSupport ((dualEquiv E).symm χ)
  · simp [he, ← h]
  · simp [he, ← h]

/-- In characteristic $p \neq 2$, the dual group $X(\mathbb{E})$ is canonically isomorphic to
$\mathrm{Hom}(\mathbb{E}, \overline{\mathbb{F}}_p^\times)$, since every element of $\mathbb{E}$
has order dividing $2$. -/
noncomputable def dualEquivAlgBarUnits (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (E : Type*) [Finite E] :
    EdgeGroup E ≃* (EdgeGroup E →* (AlgBar p)ˣ) := by
  classical
  have hinj : Function.Injective (Units.map (Int.castRingHom (AlgBar p)).toMonoidHom) := by
    intro u v h
    rcases Int.units_eq_one_or u with hu | hu <;> rcases Int.units_eq_one_or v with hv | hv
    · simp [hu, hv]
    · exfalso
      have hval : (1 : AlgBar p) = -1 := by
        simpa [hu, hv] using congrArg Units.val h
      exact neg_one_ne_one_algBar hp hval.symm
    · exfalso
      have hval : (-1 : AlgBar p) = 1 := by
        simpa [hu, hv] using congrArg Units.val h
      exact neg_one_ne_one_algBar hp hval
    · simp [hu, hv]
  let toUnits : DualGroup E →* (EdgeGroup E →* (AlgBar p)ˣ) :=
    { toFun := fun χ ↦ (Units.map (Int.castRingHom (AlgBar p)).toMonoidHom).comp χ
      map_one' := by ext a; simp
      map_mul' := fun χ₁ χ₂ ↦ by ext a; simp }
  refine (dualEquiv E).trans (MulEquiv.ofBijective toUnits ⟨?_, ?_⟩)
  · intro χ₁ χ₂ h
    apply DFunLike.ext
    intro a
    exact hinj (congrArg (fun f : EdgeGroup E →* (AlgBar p)ˣ ↦ f a) h)
  · intro φ
    have hval : ∀ a : EdgeGroup E, φ a = 1 ∨ φ a = -1 := by
      intro a
      have hsq : ((φ a : (AlgBar p)ˣ) : AlgBar p) ^ 2 = 1 := by
        rw [sq, ← Units.val_mul, ← map_mul, edgeGroup_mul_self, map_one, Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; exact Units.ext h1
      · right; exact Units.ext (by simpa using h1)
    have hne : (-1 : (AlgBar p)ˣ) ≠ 1 := fun h ↦
      neg_one_ne_one_algBar hp (congrArg Units.val h)
    let χ : DualGroup E :=
      { toFun := fun a ↦ if φ a = 1 then (1 : ℤˣ) else -1
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rcases hval a with ha | ha <;> rcases hval b with hb | hb <;>
            simp [ha, hb, hne] }
    refine ⟨χ, ?_⟩
    apply DFunLike.ext
    intro a
    rcases hval a with ha | ha <;> simp [toUnits, χ, ha, hne]

end EdgeGroup

/-! ### Edge-induced subgraphs, $\gamma$, $\rho_\Gamma$, and $\mathbb{V}(\Gamma)$ (§3–§4) -/

section GraphRep

/-- The subgraph $\Gamma(a)$ of `G` induced by the edges in $\sigma(a)$ (`edgeSupport a`),
defined via the canonical `Graph.matchingSubgraph` construction. -/
def edgeInducedSubgraph {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) : Graph α β :=
  G.matchingSubgraph (edgeSupport a : Set E(G))

lemma edgeInducedSubgraph_def {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    edgeInducedSubgraph G a = G.matchingSubgraph (edgeSupport a : Set E(G)) := by
  rfl

lemma vertexSet_edgeInducedSubgraph {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    V(edgeInducedSubgraph G a) = {x : α | ∃ e ∈ edgeSupport a, G.Inc e.1 x} := by
  ext x
  simp [edgeInducedSubgraph, Graph.vertexSet_matchingSubgraph, Graph.mem_matchingSupport]

lemma edgeSet_edgeInducedSubgraph {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    E(edgeInducedSubgraph G a) = Subtype.val '' (edgeSupport a : Set E(G)) :=
  Graph.edgeSet_matchingSubgraph

lemma edgeInducedSubgraph_inc {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G))
    {e : β} {x : α} :
    (edgeInducedSubgraph G a).Inc e x ↔
      ∃ he : e ∈ E(G), (⟨e, he⟩ : E(G)) ∈ edgeSupport a ∧ G.Inc e x := by
  simp [edgeInducedSubgraph, Graph.matchingSubgraph_inc]

lemma edgeInducedSubgraph_isLink {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G))
    {e : β} {x y : α} :
    (edgeInducedSubgraph G a).IsLink e x y ↔
      ∃ he : e ∈ E(G), (⟨e, he⟩ : E(G)) ∈ edgeSupport a ∧ G.IsLink e x y := by
  simp [edgeInducedSubgraph, Graph.matchingSubgraph_isLink]

lemma edgeInducedSubgraph_le {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    edgeInducedSubgraph G a ≤ G :=
  Graph.matchingSubgraph_le G _

lemma edgeInducedSubgraph_simple {α β : Type*} (G : Graph α β) [G.Simple]
    (a : EdgeGroup E(G)) : (edgeInducedSubgraph G a).Simple :=
  Graph.Simple.anti (edgeInducedSubgraph_le G a)

@[simp]
lemma edgeInducedSubgraph_one {α β : Type*} (G : Graph α β) :
    edgeInducedSubgraph G 1 = ⊥ := by
  simp [edgeInducedSubgraph, Graph.matchingSubgraph_empty]

lemma natCard_edgeSet_edgeInducedSubgraph {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    Nat.card E(edgeInducedSubgraph G a) = (edgeSupport a).card := by
  rw [edgeSet_edgeInducedSubgraph, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The element $a_m = \bigoplus_{e \in E} e \in \mathbb{E}(\Gamma)$ supported on all edges. -/
noncomputable def allEdges {α β : Type*} (G : Graph α β) [Finite E(G)] : EdgeGroup E(G) :=
  let : Fintype E(G) := Fintype.ofFinite E(G)
  ∏ e : E(G), edgeGen e

@[simp]
lemma mem_edgeSupport_allEdges {α β : Type*} (G : Graph α β) [Finite E(G)] (e : E(G)) :
    e ∈ edgeSupport (allEdges G) := by
  have heq : allEdges G = ∏ x ∈ @Finset.univ E(G) (Fintype.ofFinite E(G)), edgeGen x := rfl
  rw [heq, edgeSupport_prod_edgeGen]
  exact @Finset.mem_univ E(G) (Fintype.ofFinite E(G)) e

lemma edgeSupport_allEdges_card {α β : Type*} (G : Graph α β) [Finite E(G)] :
    (edgeSupport (allEdges G)).card = Nat.card E(G) := by
  have : Fintype E(G) := Fintype.ofFinite E(G)
  have h : edgeSupport (allEdges G) = Finset.univ := by
    ext e; simp
  rw [h, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The incidence map $\gamma : V(\Gamma) \to \mathbb{E}(\Gamma)$ sending a vertex $x$ to the
product (sum in $\mathbb{F}_2[E]$) of all edges incident to $x$ (Equation `\ref{gamma}`). -/
noncomputable def gamma {α β : Type*} (G : Graph α β) [Finite E(G)] (x : V(G)) :
    EdgeGroup E(G) := by
  classical
  let : Fintype E(G) := Fintype.ofFinite E(G)
  exact ∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 x.1), edgeGen e

@[simp]
lemma mem_edgeSupport_gamma_iff {α β : Type*} (G : Graph α β) [Finite E(G)] (x : V(G))
    (e : E(G)) : e ∈ edgeSupport (gamma G x) ↔ G.Inc e.1 x.1 := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  have hdef : gamma G x =
      ∏ y ∈ Finset.univ.filter (fun y : E(G) ↦ G.Inc y.1 x.1), edgeGen y := by
    simp only [gamma]
    congr 1
    ext y
    simp
  rw [hdef, edgeSupport_prod_edgeGen]
  simp

/-- A vertex is isolated iff $\gamma(x) = 1$ (zero in additive notation). -/
theorem gamma_eq_one_iff_incidenceSet_empty {α β : Type*} (G : Graph α β) [Finite E(G)]
    (x : V(G)) : gamma G x = 1 ↔ G.incidenceSet x.1 = ∅ := by
  constructor
  · intro h
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
    intro hinc
    have he : (⟨e, hinc.edge_mem⟩ : E(G)) ∈ edgeSupport (gamma G x) :=
      (mem_edgeSupport_gamma_iff G x ⟨e, hinc.edge_mem⟩).mpr hinc
    rw [h, edgeSupport_one] at he
    exact Finset.notMem_empty _ he
  · intro h
    refine edgeGroup_ext_support ?_
    ext e
    simp only [mem_edgeSupport_gamma_iff, edgeSupport_one, Finset.notMem_empty, iff_false]
    intro hinc
    have : e.1 ∈ G.incidenceSet x.1 := hinc
    rw [h] at this
    exact this

/-- Degree of $x$ in the edge-induced subgraph $\Gamma(u)$ equals
$|\sigma(u) \cap \sigma(\gamma(x))|$ for a loopless graph. -/
theorem degree_edgeInducedSubgraph {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    [DecidableEq E(G)] (u : EdgeGroup E(G)) (x : V(G)) :
    (edgeInducedSubgraph G u).degree x.1 = (edgeSupport u ∩ edgeSupport (gamma G x)).card := by
  have hle : edgeInducedSubgraph G u ≤ G := edgeInducedSubgraph_le G u
  have : (edgeInducedSubgraph G u).Loopless := Graph.Loopless.anti hle
  have : Finite E(edgeInducedSubgraph G u) :=
    Set.Finite.subset (Set.toFinite E(G)) hle.edgeSet_mono
  rw [Graph.degree_eq_ncard_add_ncard_of_finite]
  have hloop : (edgeInducedSubgraph G u).loopSet x.1 = ∅ := by
    ext e
    simp
  rw [hloop, Set.ncard_empty, add_zero]
  have himg : (edgeInducedSubgraph G u).incidenceSet x.1 =
      Subtype.val '' ((edgeSupport u ∩ edgeSupport (gamma G x) : Finset E(G)) : Set E(G)) := by
    ext e
    simp only [Graph.mem_incidenceSet, edgeInducedSubgraph_inc, Set.mem_image, Finset.mem_coe,
      Finset.mem_inter, mem_edgeSupport_gamma_iff]
    constructor
    · rintro ⟨he, hmem, hinc⟩
      exact ⟨⟨e, he⟩, ⟨hmem, hinc⟩, rfl⟩
    · rintro ⟨⟨e', he'⟩, ⟨hmem, hinc⟩, rfl⟩
      exact ⟨he', hmem, hinc⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The degree of a vertex $x$ in a loopless finite-edge graph equals $|\sigma(\gamma(x))|$. -/
theorem card_edgeSupport_gamma {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (x : V(G)) : (edgeSupport (gamma G x)).card = G.degree x.1 := by
  classical
  have h := degree_edgeInducedSubgraph G (allEdges G) x
  have hinter : edgeSupport (allEdges G) ∩ edgeSupport (gamma G x) = edgeSupport (gamma G x) := by
    ext e
    simp
  rw [hinter] at h
  rw [← h]
  have hinc : (edgeInducedSubgraph G (allEdges G)).incidenceSet x.1 = G.incidenceSet x.1 := by
    ext e
    simp only [Graph.mem_incidenceSet, edgeInducedSubgraph_inc]
    exact ⟨fun ⟨_, _, hinc⟩ ↦ hinc, fun hinc ↦ ⟨hinc.edge_mem, mem_edgeSupport_allEdges G _, hinc⟩⟩
  have hle := edgeInducedSubgraph_le G (allEdges G)
  have : (edgeInducedSubgraph G (allEdges G)).Loopless := Graph.Loopless.anti hle
  have : Finite E(edgeInducedSubgraph G (allEdges G)) :=
    Set.Finite.subset (Set.toFinite E(G)) hle.edgeSet_mono
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.degree_eq_ncard_add_ncard_of_finite, hinc]
  have h1 : (edgeInducedSubgraph G (allEdges G)).loopSet x.1 = ∅ := by
    ext e; simp
  have h2 : G.loopSet x.1 = ∅ := by
    ext e; simp
  rw [h1, h2]

/-- Equation `\ref{carac}`: $\chi_{\gamma(x)}(e) = -1$ if $x \in \varepsilon(e)$, else $1$. -/
@[simp]
lemma dualChar_gamma_edgeGen {α β : Type*} (G : Graph α β) [Finite E(G)] (x : V(G))
    (e : E(G)) [Decidable (G.Inc e.1 x.1)] :
    dualChar (gamma G x) (edgeGen e) = if G.Inc e.1 x.1 then (-1 : ℤˣ) else 1 := by
  classical
  rw [dualChar_apply_edgeGen]
  by_cases h : G.Inc e.1 x.1 <;> simp [h]

/-- Equation `\ref{ki}`: $\chi_{\gamma(x)}(u) = (-1)^{\deg_{\Gamma(u)}(x)}$ in `ℤˣ`. -/
theorem dualChar_gamma_eq_neg_one_pow_degree {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite E(G)] (x : V(G)) (u : EdgeGroup E(G)) :
    dualChar (gamma G x) u = (-1 : ℤˣ) ^ (edgeInducedSubgraph G u).degree x.1 := by
  classical
  rw [dualChar_apply_eq_neg_one_pow_inter, degree_edgeInducedSubgraph]

/-- Equation `\ref{ki}` evaluated in $\overline{\mathbb{F}}_p$. -/
theorem evalChar_dualChar_gamma_eq_neg_one_pow_degree (p : ℕ) [Fact p.Prime]
    {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)] (x : V(G)) (u : EdgeGroup E(G)) :
    evalChar p (dualChar (gamma G x)) u =
      (-1 : AlgBar p) ^ (edgeInducedSubgraph G u).degree x.1 := by
  rw [evalChar, dualChar_gamma_eq_neg_one_pow_degree]
  simp

/-- The vertex vector space $\mathbb{V}(\Gamma) = \overline{\mathbb{F}}_p[V]$. -/
abbrev VertexSpace (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) : Type _ :=
  V(G) →₀ AlgBar p

/-- The canonical basis vector corresponding to a vertex `x : V(G)`. -/
noncomputable def vertexBasis (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) (x : V(G)) :
    VertexSpace p G :=
  Finsupp.single x (1 : AlgBar p)

lemma vertexBasis_def (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) (x : V(G)) :
    vertexBasis p G x = Finsupp.single x (1 : AlgBar p) := by
  rfl

/-- The linear endomorphism of $\mathbb{V}(\Gamma)$ scaling each basis vertex $x$ by
$\chi_{\gamma(x)}(a)$. -/
private noncomputable def graphRepEnd (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [Finite E(G)] (a : EdgeGroup E(G)) : Module.End (AlgBar p) (VertexSpace p G) where
  toFun v :=
    Finsupp.onFinset v.support (fun x ↦ evalChar p (dualChar (gamma G x)) a * v x)
      (fun x hx ↦ by
        by_contra h
        have hv0 : v x = 0 := Finsupp.notMem_support_iff.mp h
        simp [hv0] at hx)
  map_add' v w := by
    ext x
    simp [mul_add]
  map_smul' c v := by
    ext x
    simp [mul_left_comm]

/-- Equation `\ref{rho}`: the $\overline{\mathbb{F}}_p$-representation $\rho_\Gamma$ of
$\mathbb{E}(\Gamma)$ on $\mathbb{V}(\Gamma)$, acting on basis vertices by
$\rho_\Gamma(a)(x) = \chi_{\gamma(x)}(a) x$. -/
noncomputable def graphRep (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)] :
    Representation (AlgBar p) (EdgeGroup E(G)) (VertexSpace p G) where
  toFun := graphRepEnd p G
  map_one' := by
    ext x y
    simp [graphRepEnd]
  map_mul' a b := by
    ext x y
    simp [graphRepEnd, mul_assoc]

@[simp]
lemma graphRep_apply_apply (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) (v : VertexSpace p G) (x : V(G)) :
    graphRep p G a v x = evalChar p (dualChar (gamma G x)) a * v x := by
  simp [graphRep, graphRepEnd]

@[simp]
lemma graphRep_apply_single (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) (x : V(G)) (c : AlgBar p) :
    graphRep p G a (Finsupp.single x c) =
      evalChar p (dualChar (gamma G x)) a • Finsupp.single x c := by
  classical
  ext y
  rw [graphRep_apply_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with hxy
  · subst hxy; rfl
  · simp

@[simp]
lemma graphRep_apply_basis (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) (x : V(G)) :
    graphRep p G a (vertexBasis p G x) =
      evalChar p (dualChar (gamma G x)) a • vertexBasis p G x :=
  graphRep_apply_single p G a x 1

/-- Every $\rho_\Gamma(a)$ is an involution, so $\rho_\Gamma(a) \in \mathrm{GL}(\mathbb{V})$. -/
theorem graphRep_sq (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) : graphRep p G a ∘ₗ graphRep p G a = LinearMap.id := by
  rw [← Module.End.mul_eq_comp, ← map_mul, edgeGroup_mul_self, map_one]
  rfl

/-- The degree of $\rho_\Gamma$ is $\dim_{\overline{\mathbb{F}}_p} \mathbb{V}(\Gamma) = |V|$. -/
theorem finrank_vertexSpace (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite V(G)] :
    Module.finrank (AlgBar p) (VertexSpace p G) = Nat.card V(G) := by
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- The group algebra $R = \overline{\mathbb{F}}_p[\mathbb{E}]$ (Section 4). -/
abbrev GroupAlgebra (p : ℕ) [Fact p.Prime] (E : Type*) : Type _ :=
  MonoidAlgebra (AlgBar p) (EdgeGroup E)

/-- The $R$-module $\mathbb{V}(\Gamma)$ associated to `G` (Section 4). -/
abbrev GraphModule (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)] : Type _ :=
  (graphRep p G).asModule

end GraphRep

/-! ### Character, signature, and thinness (Section 7 Equations 724–745) -/

section CharacterDefs

/-- The character $\chi_{\rho_\Gamma}(a) = \mathrm{Tr}(\rho_\Gamma(a))$ (Equation 724). -/
noncomputable def graphChar (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) : AlgBar p :=
  (graphRep p G).character a

lemma graphChar_def (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]
    (a : EdgeGroup E(G)) : graphChar p G a = (graphRep p G).character a := by
  rfl

/-- The character $\chi_{\rho_\Gamma}(a)$ equals the sum of $\chi_{\gamma(x)}(a)$ over all
vertices $x \in V(\Gamma)$. -/
theorem graphChar_eq_finsum_evalChar (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (a : EdgeGroup E(G)) :
    graphChar p G a = ∑ᶠ x : V(G), evalChar p (dualChar (gamma G x)) a := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [graphChar, Representation.character,
    LinearMap.trace_eq_matrix_trace (AlgBar p) (Finsupp.basisSingleOne) (graphRep p G a),
    Matrix.trace, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, Finsupp.basisSingleOne]

/-- Equation (729): $\chi_\rho(a) = \sum_{x \in V} (-1)^{\deg_{\Gamma(a)}(x)}$. -/
theorem graphChar_eq_finsum_degree (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (a : EdgeGroup E(G)) :
    graphChar p G a = ∑ᶠ x : V(G), (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1 := by
  rw [graphChar_eq_finsum_evalChar]
  congr 1
  ext x
  exact evalChar_dualChar_gamma_eq_neg_one_pow_degree p G x a

/-- The signature $s_\rho(a) = \sum_{x \in V(\Gamma(a))} (-1)^{\deg_{\Gamma(a)}(x)}$
(Equation 735). -/
noncomputable def signature (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    (a : EdgeGroup E(G)) : AlgBar p :=
  ∑ᶠ x : V(edgeInducedSubgraph G a), (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1

lemma signature_def (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    signature p G a =
      ∑ᶠ x : V(edgeInducedSubgraph G a),
        (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1 := by
  rfl

/-- The thinness $t(a) = |V(\Gamma) \setminus V(\Gamma(a))|$ (Equation 739). -/
noncomputable def thinness {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) : ℕ :=
  (V(G) \ V(edgeInducedSubgraph G a)).ncard

lemma thinness_def {α β : Type*} (G : Graph α β) (a : EdgeGroup E(G)) :
    thinness G a = (V(G) \ V(edgeInducedSubgraph G a)).ncard := by
  rfl

/-- Equation (744): $\chi_\rho(a) = s_\rho(a) + \overline{t(a)}$. -/
theorem graphChar_eq_signature_add_thinness (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (a : EdgeGroup E(G)) :
    graphChar p G a = signature p G a + (thinness G a : AlgBar p) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have hsub : V(edgeInducedSubgraph G a) ⊆ V(G) := (edgeInducedSubgraph_le G a).vertexSet_mono
  have hfinSub : Finite V(edgeInducedSubgraph G a) :=
    Set.Finite.subset (Set.toFinite V(G)) hsub
  have : Fintype V(edgeInducedSubgraph G a) := Fintype.ofFinite _
  rw [graphChar_eq_finsum_degree, signature, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V(G)))
    (p := fun x : V(G) ↦ x.1 ∈ V(edgeInducedSubgraph G a))
    (f := fun x : V(G) ↦ (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro y _
      exact ⟨⟨y.1, hsub y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
    · intro x _; rfl
  · have hconst : ∀ x ∈ Finset.univ.filter (fun x : V(G) ↦ x.1 ∉ V(edgeInducedSubgraph G a)),
        (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1 = (1 : AlgBar p) := by
      intro x hx
      rw [Graph.degree_eq_zero_of_notMem (Finset.mem_filter.mp hx).2, pow_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [thinness]
    have himg : V(G) \ V(edgeInducedSubgraph G a) =
        Subtype.val '' ((Finset.univ.filter (fun x : V(G) ↦
          x.1 ∉ V(edgeInducedSubgraph G a)) : Finset V(G)) : Set V(G)) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx, hnx⟩ ↦ ⟨⟨x, hx⟩, hnx, rfl⟩, fun ⟨⟨y, hy⟩, hny, hyx⟩ ↦ hyx ▸ ⟨hy, hny⟩⟩
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

end CharacterDefs

/-! ### `m`-graphs, `m`-isomorphisms, and representations of $\mathbb{E}_m$ (Section 6.1–6.3) -/

section MGraph

/-- An `m`-graph is a graph whose edge set is the canonical $m$-element set `Fin m`
($\mathcal{E}_m = \{1, \dots, m\}$). -/
def IsMGraph {α : Type*} {m : ℕ} (G : Graph α (Fin m)) : Prop :=
  E(G) = Set.univ

lemma isMGraph_def {α : Type*} {m : ℕ} (G : Graph α (Fin m)) :
    IsMGraph G ↔ E(G) = Set.univ := by
  rfl

/-- An `m`-isomorphism between two `m`-graphs is a graph isomorphism with identity edge map
$(f, \mathrm{Id}_{\mathcal{E}_m})$. -/
@[ext]
structure MGraphIso {α α' : Type*} {m : ℕ} (G : Graph α (Fin m)) (G' : Graph α' (Fin m)) where
  /-- The bijection on vertex sets. -/
  vertexEquiv : V(G) ≃ V(G')
  /-- Preservation of edge incidence for every edge index `i : Fin m`. -/
  map_isLink_iff : ∀ (i : Fin m) (x y : V(G)),
    G.IsLink i x.1 y.1 ↔ G'.IsLink i (vertexEquiv x).1 (vertexEquiv y).1

/-- Reflexivity of `MGraphIso`. -/
def MGraphIso.refl {α : Type*} {m : ℕ} (G : Graph α (Fin m)) : MGraphIso G G where
  vertexEquiv := Equiv.refl _
  map_isLink_iff _ _ _ := Iff.rfl

/-- Symmetry of `MGraphIso`. -/
def MGraphIso.symm {α α' : Type*} {m : ℕ} {G : Graph α (Fin m)} {G' : Graph α' (Fin m)}
    (Φ : MGraphIso G G') : MGraphIso G' G where
  vertexEquiv := Φ.vertexEquiv.symm
  map_isLink_iff i x y := by
    simpa using (Φ.map_isLink_iff i (Φ.vertexEquiv.symm x) (Φ.vertexEquiv.symm y)).symm

/-- Transitivity of `MGraphIso`. -/
def MGraphIso.trans {α α' α'' : Type*} {m : ℕ} {G : Graph α (Fin m)} {G' : Graph α' (Fin m)}
    {G'' : Graph α'' (Fin m)} (Φ : MGraphIso G G') (Ψ : MGraphIso G' G'') :
    MGraphIso G G'' where
  vertexEquiv := Φ.vertexEquiv.trans Ψ.vertexEquiv
  map_isLink_iff i x y := (Φ.map_isLink_iff i x y).trans (Ψ.map_isLink_iff i _ _)

/-- An `m`-isomorphism preserves incidence for every edge index `i : Fin m`. -/
lemma MGraphIso.map_inc_iff {α α' : Type*} {m : ℕ} {G : Graph α (Fin m)} {G' : Graph α' (Fin m)}
    (Φ : MGraphIso G G') (i : Fin m) (x : V(G)) :
    G'.Inc i (Φ.vertexEquiv x).1 ↔ G.Inc i x.1 := by
  constructor
  · rintro ⟨y', hy'⟩
    have hy : G.IsLink i x.1 (Φ.vertexEquiv.symm ⟨y', hy'.right_mem⟩).1 :=
      (Φ.map_isLink_iff i x _).mpr (by simpa using hy')
    exact hy.inc_left
  · rintro ⟨y, hy⟩
    exact ((Φ.map_isLink_iff i x ⟨y, hy.right_mem⟩).mp hy).inc_left

/-- Every `m`-isomorphism between `m`-graphs induces an underlying `Graph.Iso` whose edge map is
the identity on `Fin m`. -/
def MGraphIso.toGraphIso {α α' : Type*} {m : ℕ} {G : Graph α (Fin m)} {G' : Graph α' (Fin m)}
    (hG : IsMGraph G) (hG' : IsMGraph G') (Φ : MGraphIso G G') : G.Iso G' where
  vertexEquiv := Φ.vertexEquiv
  edgeEquiv :=
    { toFun := fun e ↦ ⟨e.1, ((isMGraph_def G').mp hG') ▸ Set.mem_univ e.1⟩
      invFun := fun e ↦ ⟨e.1, ((isMGraph_def G).mp hG) ▸ Set.mem_univ e.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_isLink_iff e x y := (Φ.map_isLink_iff e.1 x y).symm

/-- Two `m`-graphs are `m`-isomorphic iff there is a `Graph.Iso` whose edge bijection fixes every
edge index in `Fin m`. -/
theorem mGraphIso_iff_exists_iso_edgeEquiv_id {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} (hG : IsMGraph G) (hG' : IsMGraph G') :
    Nonempty (MGraphIso G G') ↔
      ∃ Φ : G.Iso G', ∀ e : E(G), (Φ.edgeEquiv e : Fin m) = e.1 := by
  constructor
  · rintro ⟨Φ⟩
    exact ⟨Φ.toGraphIso hG hG', fun _ ↦ rfl⟩
  · rintro ⟨Φ, hΦ⟩
    refine ⟨⟨Φ.vertexEquiv, fun i x y ↦ ?_⟩⟩
    have hi : i ∈ E(G) := ((isMGraph_def G).mp hG) ▸ Set.mem_univ i
    have hlink := Φ.map_isLink_iff ⟨i, hi⟩ x y
    simpa [hΦ ⟨i, hi⟩] using hlink.symm

/-- Copy of a graph `G` to an `m`-graph via an edge bijection `φ : E(G) ≃ Fin m` (Section 6.1). -/
def copyToMGraph {α β : Type*} {m : ℕ} (G : Graph α β) (φ : E(G) ≃ Fin m) : Graph α (Fin m) where
  vertexSet := V(G)
  edgeSet := Set.univ
  IsLink i x y := G.IsLink (φ.symm i).1 x y
  isLink_symm i _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := h₁.left_eq_or_eq h₂
  edge_mem_iff_exists_isLink i := by
    simp only [Set.mem_univ, true_iff]
    exact G.exists_isLink_of_mem_edgeSet (φ.symm i).2

@[simp]
lemma vertexSet_copyToMGraph {α β : Type*} {m : ℕ} (G : Graph α β) (φ : E(G) ≃ Fin m) :
    V(copyToMGraph G φ) = V(G) := by
  rfl

lemma isMGraph_copyToMGraph {α β : Type*} {m : ℕ} (G : Graph α β) (φ : E(G) ≃ Fin m) :
    IsMGraph (copyToMGraph G φ) := by
  rfl

@[simp]
lemma copyToMGraph_isLink {α β : Type*} {m : ℕ} (G : Graph α β) (φ : E(G) ≃ Fin m)
    (i : Fin m) (x y : α) :
    (copyToMGraph G φ).IsLink i x y ↔ G.IsLink (φ.symm i).1 x y := by
  rfl

lemma simple_copyToMGraph {α β : Type*} {m : ℕ} (G : Graph α β) [G.Simple]
    (φ : E(G) ≃ Fin m) : (copyToMGraph G φ).Simple where
  not_isLoopAt i x h := G.not_isLoopAt (φ.symm i).1 x h
  eq_of_isLink i j x y hi hj := by
    have heq : (φ.symm i).1 = (φ.symm j).1 := Graph.IsLink.eq hi hj
    exact φ.symm.injective (Subtype.ext heq)

/-- The canonical graph isomorphism $(\mathrm{Id}_V, \varphi^\#) : \Gamma \xrightarrow{\sim}
\Gamma_m$ to the `m`-graph copy. -/
def copyToMGraphIso {α β : Type*} {m : ℕ} (G : Graph α β) (φ : E(G) ≃ Fin m) :
    G.Iso (copyToMGraph G φ) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := φ.trans (Equiv.Set.univ (Fin m)).symm
  map_isLink_iff e x y := by
    change G.IsLink (φ.symm (φ e)).1 x.1 y.1 ↔ G.IsLink e.1 x.1 y.1
    simp

/-- The canonical bijection `E(G) ≃ Fin m` for an `m`-graph. -/
def mEdgeSetEquiv {α : Type*} {m : ℕ} {G : Graph α (Fin m)} (hG : IsMGraph G) :
    E(G) ≃ Fin m where
  toFun e := e.1
  invFun i := ⟨i, ((isMGraph_def G).mp hG) ▸ Set.mem_univ i⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

@[simp]
lemma mEdgeSetEquiv_apply {α : Type*} {m : ℕ} {G : Graph α (Fin m)} (hG : IsMGraph G)
    (e : E(G)) : mEdgeSetEquiv hG e = e.1 := by
  rfl

@[simp]
lemma mEdgeSetEquiv_symm_apply {α : Type*} {m : ℕ} {G : Graph α (Fin m)} (hG : IsMGraph G)
    (i : Fin m) : ((mEdgeSetEquiv hG).symm i : Fin m) = i := by
  rfl

/-- The incidence map $\gamma : V(\Gamma_m) \to \mathbb{E}_m$ for an `m`-graph. -/
noncomputable def mGamma {α : Type*} {m : ℕ} (G : Graph α (Fin m)) (x : V(G)) :
    EdgeGroup (Fin m) := by
  classical
  exact ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ G.Inc i x.1), edgeGen i

@[simp]
lemma mem_edgeSupport_mGamma_iff {α : Type*} {m : ℕ} (G : Graph α (Fin m)) (x : V(G))
    (i : Fin m) : i ∈ edgeSupport (mGamma G x) ↔ G.Inc i x.1 := by
  classical
  have hdef : mGamma G x =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ G.Inc j x.1), edgeGen j := rfl
  rw [hdef, edgeSupport_prod_edgeGen]
  simp

/-- Transporting `gamma G x` along `mEdgeSetEquiv hG` yields `mGamma G x`. -/
theorem edgeGroupCongr_gamma_eq_mGamma {α : Type*} {m : ℕ} {G : Graph α (Fin m)}
    (hG : IsMGraph G) (x : V(G)) :
    edgeGroupCongr (mEdgeSetEquiv hG) (gamma G x) = mGamma G x := by
  refine edgeGroup_ext_support ?_
  ext i
  rw [mem_edgeSupport_edgeGroupCongr, mem_edgeSupport_gamma_iff, mem_edgeSupport_mGamma_iff,
    mEdgeSetEquiv_symm_apply]

/-- The linear endomorphism of $\mathbb{V}(\Gamma_m)$ for an `m`-graph. -/
private noncomputable def mGraphRepEnd (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ}
    (G : Graph α (Fin m)) (a : EdgeGroup (Fin m)) :
    Module.End (AlgBar p) (VertexSpace p G) where
  toFun v :=
    Finsupp.onFinset v.support (fun x ↦ evalChar p (dualChar (mGamma G x)) a * v x)
      (fun x hx ↦ by
        by_contra h
        have hv0 : v x = 0 := Finsupp.notMem_support_iff.mp h
        simp [hv0] at hx)
  map_add' v w := by
    ext x
    simp [mul_add]
  map_smul' c v := by
    ext x
    simp [mul_left_comm]

/-- The $\overline{\mathbb{F}}_p$-representation $\rho_{\Gamma_m}$ of the common group
$\mathbb{E}_m$ associated to an `m`-graph $\Gamma_m$ (Section 6.3). -/
noncomputable def mGraphRep (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m)) :
    Representation (AlgBar p) (EdgeGroup (Fin m)) (VertexSpace p G) where
  toFun := mGraphRepEnd p G
  map_one' := by
    ext x y
    simp [mGraphRepEnd]
  map_mul' a b := by
    ext x y
    simp [mGraphRepEnd, mul_assoc]

@[simp]
lemma mGraphRep_apply_apply (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (a : EdgeGroup (Fin m)) (v : VertexSpace p G) (x : V(G)) :
    mGraphRep p G a v x = evalChar p (dualChar (mGamma G x)) a * v x := by
  simp [mGraphRep, mGraphRepEnd]

@[simp]
lemma mGraphRep_apply_single (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (a : EdgeGroup (Fin m)) (x : V(G)) (c : AlgBar p) :
    mGraphRep p G a (Finsupp.single x c) =
      evalChar p (dualChar (mGamma G x)) a • Finsupp.single x c := by
  classical
  ext y
  rw [mGraphRep_apply_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with hxy
  · subst hxy; rfl
  · simp

@[simp]
lemma mGraphRep_apply_basis (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (a : EdgeGroup (Fin m)) (x : V(G)) :
    mGraphRep p G a (vertexBasis p G x) =
      evalChar p (dualChar (mGamma G x)) a • vertexBasis p G x :=
  mGraphRep_apply_single p G a x 1

/-- The $R_m$-module $\mathbb{V}(\Gamma_m)$ associated to an `m`-graph. -/
abbrev MGraphModule (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m)) : Type _ :=
  (mGraphRep p G).asModule

/-- The character $\chi_{\Gamma_m} = \mathrm{Tr}(\rho_{\Gamma_m})$ of an `m`-graph. -/
noncomputable def mGraphChar (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (a : EdgeGroup (Fin m)) : AlgBar p :=
  (mGraphRep p G).character a

lemma mGraphChar_def (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ} (G : Graph α (Fin m))
    (a : EdgeGroup (Fin m)) : mGraphChar p G a = (mGraphRep p G).character a := by
  rfl

/-- Compatibility between `mGraphRep` and `graphRep` under `mEdgeSetEquiv`. -/
theorem mGraphRep_comp_edgeGroupCongr (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ}
    {G : Graph α (Fin m)} (hG : IsMGraph G) (a : EdgeGroup E(G)) :
    mGraphRep p G (edgeGroupCongr (mEdgeSetEquiv hG) a) = graphRep p G a := by
  apply LinearMap.ext
  intro v
  ext x
  rw [mGraphRep_apply_apply, graphRep_apply_apply]
  congr 1
  rw [← edgeGroupCongr_gamma_eq_mGamma hG x, evalChar, evalChar]
  congr 2
  classical
  rw [dualChar_apply_eq_neg_one_pow_inter, dualChar_apply_eq_neg_one_pow_inter]
  congr 1
  have himg : edgeSupport (edgeGroupCongr (mEdgeSetEquiv hG) a) ∩
      edgeSupport (edgeGroupCongr (mEdgeSetEquiv hG) (gamma G x)) =
      (edgeSupport a ∩ edgeSupport (gamma G x)).map (mEdgeSetEquiv hG).toEmbedding := by
    ext i
    simp [mem_edgeSupport_edgeGroupCongr]
  rw [himg, Finset.card_map]

/-- Compatibility between `mGraphChar` and `graphChar` under `mEdgeSetEquiv`. -/
theorem mGraphChar_comp_edgeGroupCongr (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ}
    {G : Graph α (Fin m)} (hG : IsMGraph G) (a : EdgeGroup E(G)) :
    mGraphChar p G (edgeGroupCongr (mEdgeSetEquiv hG) a) = graphChar p G a := by
  rw [mGraphChar, graphChar, Representation.character, Representation.character,
    mGraphRep_comp_edgeGroupCongr p hG]

/-- Evaluation formula for `mGraphChar`: sum of $\chi_{\gamma(x)}(a)$ over $x \in V(\Gamma_m)$. -/
theorem mGraphChar_eq_finsum_evalChar (p : ℕ) [Fact p.Prime] {α : Type*} {m : ℕ}
    (G : Graph α (Fin m)) [Finite V(G)] (a : EdgeGroup (Fin m)) :
    mGraphChar p G a = ∑ᶠ x : V(G), evalChar p (dualChar (mGamma G x)) a := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [mGraphChar, Representation.character,
    LinearMap.trace_eq_matrix_trace (AlgBar p) (Finsupp.basisSingleOne) (mGraphRep p G a),
    Matrix.trace, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, Finsupp.basisSingleOne]

end MGraph

end Papers.arxiv_2607_15287
