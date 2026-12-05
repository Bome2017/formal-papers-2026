module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Condrey, "Privacy-Preserving Proof of
   Human Authorship via Zero-Knowledge Process Attestation", arXiv:2603.00179 (v3),
   https://arxiv.org/abs/2603.00179. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2603_00179.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Privacy-Preserving Behavioral Commitments

Formalization of Section V of *Privacy-Preserving Proof of Human Authorship via Zero-Knowledge
Process Attestation* (`arXiv:2603.00179v3`), covering Pedersen behavioral feature commitments over
prime-order commutative groups, aggregate session commitments, information-theoretic perfect hiding
(single features, vectors, and aggregate sessions), computational binding via discrete-logarithm
extraction and asymptotic negligibility reduction, Bulletproof range bounds and communication size,
homomorphic temporal ordering delta commitments, and concrete prime-order group witnesses.

## Main declarations

- `pedersenCommit`, `pedersenSessionCommit`, `pedersenCommitZMod`, `pedersenSessionCommitZMod`,
  `pedersenVectorCommitZMod`, and homomorphic aggregation identities.
- `existsUnique_randomness_pedersenCommitZMod`, `map_uniformFintype_pedersenCommitZMod`,
  `pedersenCommitZMod_perfectly_hiding`, `pedersenVectorCommitZMod_perfectly_hiding`,
  `map_uniformFintype_pedersenSessionCommitZMod`, `pedersenSessionCommitZMod_perfectly_hiding`.
- `extractDiscreteLog`, `pow_extractDiscreteLog_eq_of_collision`,
  `exists_feature_collision_extractDiscreteLog`, `pedersenCollisionProb`,
  `discreteLogSuccessProb`, `pedersen_collision_prob_le_dl_prob`,
  `pedersen_binding_of_dl_hardness`, `pedersenVectorCollisionProb`,
  `extractVectorDiscreteLog`, `pedersenVector_collision_prob_le_dl_prob`,
  `pedersenVector_binding_of_dl_hardness`.
- `inPopulationRange`, `bulletproofGroupElements`, `bulletproofGroupElements_12_16`,
  `temporalDeltaCommit`, `prod_temporalDeltaCommit_eq`, `session_duration_mem_Icc_of_step_bounds`.

## Source correspondence

In `paper.tex`:
- Section V.A, Equations (5)–(6): `pedersenCommit`, `pedersenSessionCommit`, `pedersenCommitZMod`,
  `pedersenSessionCommitZMod`, `pedersenVectorCommitZMod` and homomorphisms.
- `\label{thm:commitment}` (Commitment Security): `existsUnique_randomness_pedersenCommitZMod`,
  `pedersenCommitZMod_perfectly_hiding`, `pedersenVectorCommitZMod_perfectly_hiding`,
  `map_uniformFintype_pedersenSessionCommitZMod`, `pedersenSessionCommitZMod_perfectly_hiding`,
  `extractDiscreteLog`, `pow_extractDiscreteLog_eq_of_collision`,
  `pedersen_collision_prob_le_dl_prob`, `pedersen_binding_of_dl_hardness`.
- Section V.B, Equation (7): `populationLowerBound`, `populationUpperBound`, `inPopulationRange`,
  `populationRangeWidth`, `bulletproofGroupElements`, `bulletproofGroupElements_12_16`.
- Section V.C, Equation (8): `temporalDeltaCommit`, `temporalDeltaCommit_pedersenCommit`,
  `temporalDeltaCommit_pedersenCommitZMod`, `prod_temporalDeltaCommit_eq`,
  `session_duration_mem_Icc_of_step_bounds`.
- Concrete witnesses (`Multiplicative (ZMod 7)`): `exampleGeneratorG`, `exampleGeneratorH`,
  `card_multiplicative_zmod_seven`, `orderOf_exampleGeneratorG`, `orderOf_exampleGeneratorH`,
  `example_pedersenCommitZMod_perfectly_hiding`, `example_collision_extracts_discreteLog`.
-/

public section

namespace Papers.arxiv_2603_00179

open scoped BigOperators ENNReal

/-! ### Section V.A: Pedersen Commitment Scheme over Commutative Groups -/

/-- Integer-exponent Pedersen commitment $C = g^f \cdot h^r \in G$ to a scalar feature $f \in
\mathbb{Z}$ with randomness $r \in \mathbb{Z}$ relative to group generators $g, h \in G$. -/
def pedersenCommit {G : Type*} [CommGroup G] (g h : G) (f r : ℤ) : G := g ^ f * h ^ r

/-- Definitional unfolding of `pedersenCommit`. -/
lemma pedersenCommit_def {G : Type*} [CommGroup G] (g h : G) (f r : ℤ) :
    pedersenCommit g h f r = g ^ f * h ^ r := by rfl

/-- Committing to $f = 0$ with randomness $r = 0$ yields the group identity $1$. -/
theorem pedersenCommit_zero_zero {G : Type*} [CommGroup G] (g h : G) :
    pedersenCommit g h 0 0 = 1 := by simp [pedersenCommit]

/-- Committing to $f = 0$ with randomness $r$ yields the pure blinding power $h^r$. -/
@[simp] theorem pedersenCommit_zero_left {G : Type*} [CommGroup G] (g h : G) (r : ℤ) :
    pedersenCommit g h 0 r = h ^ r := by simp [pedersenCommit]

/-- Committing to $f$ with randomness $r = 0$ yields the unblinded generator power $g^f$. -/
@[simp] theorem pedersenCommit_zero_right {G : Type*} [CommGroup G] (g h : G) (f : ℤ) :
    pedersenCommit g h f 0 = g ^ f := by simp [pedersenCommit]

/-- Additive homomorphism of integer-exponent Pedersen commitments:
$g^{f_1 + f_2} h^{r_1 + r_2} = (g^{f_1} h^{r_1}) \cdot (g^{f_2} h^{r_2})$. -/
theorem pedersenCommit_add {G : Type*} [CommGroup G] (g h : G) (f₁ f₂ r₁ r₂ : ℤ) :
    pedersenCommit g h (f₁ + f₂) (r₁ + r₂) =
      pedersenCommit g h f₁ r₁ * pedersenCommit g h f₂ r₂ := by
  simp only [pedersenCommit, zpow_add]
  exact mul_mul_mul_comm (g ^ f₁) (g ^ f₂) (h ^ r₁) (h ^ r₂)

/-- Negating both the feature and the randomness inverts the Pedersen commitment. -/
theorem pedersenCommit_neg {G : Type*} [CommGroup G] (g h : G) (f r : ℤ) :
    pedersenCommit g h (-f) (-r) = (pedersenCommit g h f r)⁻¹ := by
  simp only [pedersenCommit, zpow_neg, mul_inv]

/-- Subtractive homomorphism of integer-exponent Pedersen commitments:
$g^{f_1 - f_2} h^{r_1 - r_2} = (g^{f_1} h^{r_1}) / (g^{f_2} h^{r_2})$. -/
theorem pedersenCommit_sub {G : Type*} [CommGroup G] (g h : G) (f₁ f₂ r₁ r₂ : ℤ) :
    pedersenCommit g h (f₁ - f₂) (r₁ - r₂) =
      pedersenCommit g h f₁ r₁ / pedersenCommit g h f₂ r₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, pedersenCommit_add, pedersenCommit_neg, div_eq_mul_inv]

/-- Aggregate session commitment $C_{\mathsf{session}} = \prod_{j=1}^m C_j$ across $m$ behavioral
features $f_j \in \mathbb{Z}$ with randomness $r_j \in \mathbb{Z}$. -/
def pedersenSessionCommit {G : Type*} [CommGroup G] {m : ℕ} (g h : G) (f r : Fin m → ℤ) : G :=
  ∏ j : Fin m, pedersenCommit g h (f j) (r j)

/-- Definitional unfolding of `pedersenSessionCommit`. -/
lemma pedersenSessionCommit_def {G : Type*} [CommGroup G] {m : ℕ} (g h : G) (f r : Fin m → ℤ) :
    pedersenSessionCommit g h f r = ∏ j : Fin m, pedersenCommit g h (f j) (r j) := by rfl

private lemma prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {ι : Type*}
    (x : G) (s : Finset ι) (a : ι → ℤ) : ∏ j ∈ s, x ^ a j = x ^ (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

/-- Homomorphic session aggregation identity:
$\prod_{j=1}^m g^{f_j} h^{r_j} = g^{\sum_{j=1}^m f_j} \cdot h^{\sum_{j=1}^m r_j}$. -/
theorem pedersenSessionCommit_eq_pedersenCommit_sum {G : Type*} [CommGroup G] {m : ℕ}
    (g h : G) (f r : Fin m → ℤ) :
    pedersenSessionCommit g h f r = pedersenCommit g h (∑ j : Fin m, f j) (∑ j : Fin m, r j) := by
  simp only [pedersenSessionCommit, pedersenCommit, Finset.prod_mul_distrib,
    prod_zpow_eq_zpow_sum]

/-- Pedersen commitment $C = g^{f} \cdot h^{r} \in G$ with exponents $f, r \in \mathbb{Z}_q$ in a
group $G$ of order $q$. -/
def pedersenCommitZMod {G : Type*} [CommGroup G] {q : ℕ} (g h : G) (f r : ZMod q) : G :=
  g ^ f.val * h ^ r.val

/-- Definitional unfolding of `pedersenCommitZMod`. -/
lemma pedersenCommitZMod_def {G : Type*} [CommGroup G] {q : ℕ} (g h : G) (f r : ZMod q) :
    pedersenCommitZMod g h f r = g ^ f.val * h ^ r.val := by rfl

/-- Committing to $0 \in \mathbb{Z}_q$ with randomness $0 \in \mathbb{Z}_q$ yields $1 \in G$. -/
theorem pedersenCommitZMod_zero_zero {G : Type*} [CommGroup G] {q : ℕ} (g h : G) :
    pedersenCommitZMod g h (0 : ZMod q) 0 = 1 := by simp [pedersenCommitZMod]

/-- Committing to $0 \in \mathbb{Z}_q$ with randomness $r \in \mathbb{Z}_q$ yields $h^r$. -/
@[simp] theorem pedersenCommitZMod_zero_left {G : Type*} [CommGroup G] {q : ℕ}
    (g h : G) (r : ZMod q) : pedersenCommitZMod g h (0 : ZMod q) r = h ^ r.val := by
  simp [pedersenCommitZMod]

/-- Committing to $f \in \mathbb{Z}_q$ with randomness $0 \in \mathbb{Z}_q$ yields $g^f$. -/
@[simp] theorem pedersenCommitZMod_zero_right {G : Type*} [CommGroup G] {q : ℕ}
    (g h : G) (f : ZMod q) : pedersenCommitZMod g h f (0 : ZMod q) = g ^ f.val := by
  simp [pedersenCommitZMod]

private lemma zmod_pow_add {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {x : G}
    (hx : orderOf x = q) (a b : ZMod q) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  have hmod : x ^ ((a.val + b.val) % orderOf x) = x ^ (a.val + b.val) := pow_mod_orderOf _ _
  rw [hx] at hmod
  rw [ZMod.val_add, hmod, pow_add]

private lemma zmod_pow_mul {G : Type*} [CommGroup G] {q : ℕ} {x : G}
    (hx : orderOf x = q) (a b : ZMod q) : (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  have hmod : x ^ (a.val * b.val % orderOf x) = x ^ (a.val * b.val) := pow_mod_orderOf _ _
  rw [hx] at hmod
  rw [← pow_mul, ZMod.val_mul, hmod]

private lemma zmod_pow_sub {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {x : G}
    (hx : orderOf x = q) (a b : ZMod q) : x ^ (a - b).val = x ^ a.val / x ^ b.val := by
  calc x ^ (a - b).val
    _ = x ^ (a - b).val * x ^ b.val / x ^ b.val := (mul_div_cancel_right _ _).symm
    _ = x ^ (a - b + b).val / x ^ b.val := by rw [← zmod_pow_add hx (a - b) b]
    _ = x ^ a.val / x ^ b.val := by rw [sub_add_cancel]

/-- Additive homomorphism of $\mathbb{Z}_q$-exponent Pedersen commitments when $g, h \in G$ have
order $q$. -/
theorem pedersenCommitZMod_add {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {g h : G}
    (hg : orderOf g = q) (hh : orderOf h = q) (f₁ f₂ r₁ r₂ : ZMod q) :
    pedersenCommitZMod g h (f₁ + f₂) (r₁ + r₂) =
      pedersenCommitZMod g h f₁ r₁ * pedersenCommitZMod g h f₂ r₂ := by
  simp only [pedersenCommitZMod, zmod_pow_add hg, zmod_pow_add hh]
  exact mul_mul_mul_comm (g ^ f₁.val) (g ^ f₂.val) (h ^ r₁.val) (h ^ r₂.val)

/-- Subtractive homomorphism of $\mathbb{Z}_q$-exponent Pedersen commitments when $g, h \in G$ have
order $q$. -/
theorem pedersenCommitZMod_sub {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {g h : G}
    (hg : orderOf g = q) (hh : orderOf h = q) (f₁ f₂ r₁ r₂ : ZMod q) :
    pedersenCommitZMod g h (f₁ - f₂) (r₁ - r₂) =
      pedersenCommitZMod g h f₁ r₁ / pedersenCommitZMod g h f₂ r₂ := by
  simp only [pedersenCommitZMod, zmod_pow_sub hg, zmod_pow_sub hh, mul_div_mul_comm]

/-- Aggregate session commitment $C_{\mathsf{session}} = \prod_{j=1}^m C_j$ over $\mathbb{Z}_q$. -/
def pedersenSessionCommitZMod {G : Type*} [CommGroup G] {q m : ℕ}
    (g h : G) (f r : Fin m → ZMod q) : G :=
  ∏ j : Fin m, pedersenCommitZMod g h (f j) (r j)

/-- Definitional unfolding of `pedersenSessionCommitZMod`. -/
lemma pedersenSessionCommitZMod_def {G : Type*} [CommGroup G] {q m : ℕ}
    (g h : G) (f r : Fin m → ZMod q) :
    pedersenSessionCommitZMod g h f r = ∏ j : Fin m, pedersenCommitZMod g h (f j) (r j) := by rfl

private lemma zmod_pow_sum {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {ι : Type*} {x : G}
    (hx : orderOf x = q) (s : Finset ι) (a : ι → ZMod q) :
    x ^ (∑ j ∈ s, a j).val = ∏ j ∈ s, x ^ (a j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, zmod_pow_add hx, ih, Finset.prod_insert hi]

/-- Homomorphic session aggregation identity over $\mathbb{Z}_q$: when $g, h \in G$ have order $q$,
$\prod_{j=1}^m g^{f_j} h^{r_j} = g^{\sum_{j=1}^m f_j} \cdot h^{\sum_{j=1}^m r_j}$ in
$\mathbb{Z}_q$. -/
theorem pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum {G : Type*} [CommGroup G] {q m : ℕ}
    [NeZero q] {g h : G} (hg : orderOf g = q) (hh : orderOf h = q) (f r : Fin m → ZMod q) :
    pedersenSessionCommitZMod g h f r =
      pedersenCommitZMod g h (∑ j : Fin m, f j) (∑ j : Fin m, r j) := by
  simp only [pedersenSessionCommitZMod, pedersenCommitZMod, Finset.prod_mul_distrib,
    zmod_pow_sum hg, zmod_pow_sum hh]

/-- Componentwise Pedersen commitment vector $(g^{f_j} h^{r_j})_{j=1}^m \in G^m$ to an
$m$-dimensional behavioral feature vector $f \in \mathbb{Z}_q^m$ under randomness
$r \in \mathbb{Z}_q^m$. -/
def pedersenVectorCommitZMod {G : Type*} [CommGroup G] {q m : ℕ}
    (g h : G) (f r : Fin m → ZMod q) : Fin m → G :=
  fun j ↦ pedersenCommitZMod g h (f j) (r j)

/-- Definitional unfolding of `pedersenVectorCommitZMod`. -/
lemma pedersenVectorCommitZMod_def {G : Type*} [CommGroup G] {q m : ℕ}
    (g h : G) (f r : Fin m → ZMod q) :
    pedersenVectorCommitZMod g h f r = fun j ↦ pedersenCommitZMod g h (f j) (r j) := by rfl

/-- Pointwise evaluation of `pedersenVectorCommitZMod` at feature coordinate `j`. -/
@[simp] lemma pedersenVectorCommitZMod_apply {G : Type*} [CommGroup G] {q m : ℕ}
    (g h : G) (f r : Fin m → ZMod q) (j : Fin m) :
    pedersenVectorCommitZMod g h f r j = pedersenCommitZMod g h (f j) (r j) := by rfl

/-! ### Section V.A: Commitment Security (Perfect Hiding and Computational Binding) -/

/-- When $h \in G$ has order $q$, the randomness map $r \mapsto g^f h^r$ is injective on
$\mathbb{Z}_q$ for every generator $g \in G$ and feature $f \in \mathbb{Z}_q$. -/
theorem injective_pedersenCommitZMod_right {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] {h : G}
    (hh : orderOf h = q) (g : G) (f : ZMod q) :
    Function.Injective (pedersenCommitZMod g h f) := by
  intro r₁ r₂ hr
  have hpow : h ^ r₁.val = h ^ r₂.val := mul_left_cancel hr
  have hmod : r₁.val ≡ r₂.val [MOD orderOf h] := pow_eq_pow_iff_modEq.mp hpow
  rw [hh] at hmod
  apply ZMod.val_injective
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt r₁), Nat.mod_eq_of_lt (ZMod.val_lt r₂)] at hmod

/-- In a finite group $G$ of cardinality $q$ with $\mathrm{ord}(h) = q$, the randomness map
$r \mapsto g^f h^r$ is a bijection from $\mathbb{Z}_q$ onto $G$ for every $f \in \mathbb{Z}_q$. -/
theorem bijective_pedersenCommitZMod_right {G : Type*} [CommGroup G] [Fintype G] {q : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q) (g : G) (f : ZMod q) :
    Function.Bijective (pedersenCommitZMod g h f) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨injective_pedersenCommitZMod_right hh g f, by rw [ZMod.card, hcard]⟩

/-- Equivalence $\mathbb{Z}_q \simeq G$ induced by $r \mapsto g^f h^r$ for any fixed feature
$f \in \mathbb{Z}_q$ when $\mathrm{ord}(h) = |G| = q$. -/
noncomputable def pedersenCommitZModEquiv {G : Type*} [CommGroup G] [Fintype G] {q : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q) (g : G) (f : ZMod q) :
    ZMod q ≃ G :=
  Equiv.ofBijective (pedersenCommitZMod g h f) (bijective_pedersenCommitZMod_right hh hcard g f)

/-- For every feature $f \in \mathbb{Z}_q$ and target commitment $C \in G$, there exists a unique
blinding exponent $r \in \mathbb{Z}_q$ such that $g^f h^r = C$. -/
theorem existsUnique_randomness_pedersenCommitZMod {G : Type*} [CommGroup G] [Fintype G] {q : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (g : G) (f : ZMod q) (C : G) :
    ∃! r : ZMod q, pedersenCommitZMod g h f r = C :=
  (bijective_pedersenCommitZMod_right hh hcard g f).existsUnique C

private lemma map_uniformFintype_of_bijective {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {e : α → β} (he : Function.Bijective e) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  let eqv : α ≃ β := Equiv.ofBijective e he
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr eqv
  ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply]
  have hiff : ∀ a : α, y = e a ↔ a = eqv.symm y := fun a ↦ by
    change y = eqv a ↔ a = eqv.symm y
    rw [Equiv.eq_symm_apply, eq_comm]
  simp_rw [hiff, PMF.uniformFintype_apply, tsum_ite_eq, hcard]

/-- Under uniform randomness $r \leftarrow \mathbb{Z}_q$, the pushforward distribution of the
Pedersen commitment $g^f h^r$ is the uniform distribution `PMF.uniformFintype G` on $G$. -/
theorem map_uniformFintype_pedersenCommitZMod {G : Type*} [CommGroup G] [Fintype G] {q : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q) (g : G) (f : ZMod q) :
    (PMF.uniformFintype (ZMod q)).map (pedersenCommitZMod g h f) = PMF.uniformFintype G :=
  map_uniformFintype_of_bijective (bijective_pedersenCommitZMod_right hh hcard g f)

/-- Information-theoretic perfect hiding for single behavioral features: any two features
$f_1, f_2 \in \mathbb{Z}_q$ induce identical commitment distributions under uniform randomness
$r \leftarrow \mathbb{Z}_q$. -/
theorem pedersenCommitZMod_perfectly_hiding {G : Type*} [CommGroup G] [Fintype G] {q : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (g : G) (f₁ f₂ : ZMod q) :
    (PMF.uniformFintype (ZMod q)).map (pedersenCommitZMod g h f₁) =
      (PMF.uniformFintype (ZMod q)).map (pedersenCommitZMod g h f₂) := by
  rw [map_uniformFintype_pedersenCommitZMod hh hcard g f₁,
    map_uniformFintype_pedersenCommitZMod hh hcard g f₂]

/-- For any fixed feature vector $f \in \mathbb{Z}_q^m$, the vector commitment map
$r \mapsto (g^{f_j} h^{r_j})_{j=1}^m$ is a bijection from $\mathbb{Z}_q^m$ onto $G^m$. -/
theorem bijective_pedersenVectorCommitZMod_right {G : Type*} [CommGroup G] [Fintype G] {q m : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (g : G) (f : Fin m → ZMod q) :
    Function.Bijective (pedersenVectorCommitZMod g h f) := by
  refine ⟨fun r₁ r₂ hr ↦ funext fun j ↦ ?_, fun C ↦ ⟨fun j ↦
    (pedersenCommitZModEquiv hh hcard g (f j)).symm (C j), funext fun j ↦ ?_⟩⟩
  · exact injective_pedersenCommitZMod_right hh g (f j) (congr_fun hr j)
  · exact (pedersenCommitZModEquiv hh hcard g (f j)).apply_symm_apply (C j)

/-- Under uniform randomness $r \leftarrow \mathbb{Z}_q^m$, the vector commitment distribution
equals the uniform distribution `PMF.uniformFintype (Fin m → G)`. -/
theorem map_uniformFintype_pedersenVectorCommitZMod {G : Type*} [CommGroup G] [Fintype G]
    {q m : ℕ} [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (g : G) (f : Fin m → ZMod q) :
    (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f) =
      PMF.uniformFintype (Fin m → G) :=
  map_uniformFintype_of_bijective (bijective_pedersenVectorCommitZMod_right hh hcard g f)

/-- Information-theoretic perfect hiding for $m$-dimensional behavioral feature vectors: any two
feature vectors $f_1, f_2 \in \mathbb{Z}_q^m$ induce identical vector commitment distributions under
uniform randomness $r \leftarrow \mathbb{Z}_q^m$. -/
theorem pedersenVectorCommitZMod_perfectly_hiding {G : Type*} [CommGroup G] [Fintype G] {q m : ℕ}
    [NeZero q] {h : G} (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (g : G) (f₁ f₂ : Fin m → ZMod q) :
    (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f₁) =
      (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f₂) := by
  rw [map_uniformFintype_pedersenVectorCommitZMod hh hcard g f₁,
    map_uniformFintype_pedersenVectorCommitZMod hh hcard g f₂]

private lemma map_uniformFintype_sum_zmod {q m : ℕ} [NeZero q] [NeZero m] :
    (PMF.uniformFintype (Fin m → ZMod q)).map (fun r : Fin m → ZMod q ↦ ∑ j : Fin m, r j) =
      PMF.uniformFintype (ZMod q) := by
  let P : PMF (ZMod q) :=
    (PMF.uniformFintype (Fin m → ZMod q)).map (fun r : Fin m → ZMod q ↦ ∑ j : Fin m, r j)
  have hconst : ∀ x : ZMod q, P x = P 0 := fun x ↦ by
    let shift : (Fin m → ZMod q) ≃ (Fin m → ZMod q) :=
      { toFun := fun r ↦ Function.update r 0 (r 0 + x)
        invFun := fun r ↦ Function.update r 0 (r 0 - x)
        left_inv := fun r ↦ by simp [Function.update_idem]
        right_inv := fun r ↦ by simp [Function.update_idem] }
    have hsum : ∀ r : Fin m → ZMod q, ∑ j : Fin m, shift r j = (∑ j : Fin m, r j) + x := fun r ↦ by
      change ∑ j : Fin m, Function.update r 0 (r 0 + x) j = (∑ j : Fin m, r j) + x
      rw [Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin m)), Finset.sdiff_singleton_eq_erase,
        ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ (0 : Fin m))]
      abel
    rw [PMF.map_apply, PMF.map_apply, ← shift.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    rw [hsum r, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
    have hiff : x = (∑ j : Fin m, r j) + x ↔ (0 : ZMod q) = ∑ j : Fin m, r j :=
      ⟨fun h ↦ (add_right_cancel (h.symm.trans (zero_add x).symm)).symm,
        fun h ↦ by rw [← h, zero_add]⟩
    simp [hiff]
  have htot : (Fintype.card (ZMod q) : ℝ≥0∞) * P 0 = 1 := by
    have h1 : ∑ x : ZMod q, P x = 1 := by simpa [tsum_fintype] using P.tsum_coe
    rwa [Finset.sum_congr rfl (fun x _ ↦ hconst x), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
  have hne0 : (Fintype.card (ZMod q) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ZMod q)
  have hP0 : P 0 = (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ := by
    calc P 0 = (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ * ((Fintype.card (ZMod q) : ℝ≥0∞) * P 0) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ := by rw [htot, mul_one]
  ext x
  exact (hconst x).trans (hP0.trans (PMF.uniformFintype_apply x).symm)

/-- Under uniform randomness $r \leftarrow \mathbb{Z}_q^m$ ($m \ge 1$), the aggregate session
commitment $C_{\mathsf{session}} = \prod_{j=1}^m g^{f_j} h^{r_j}$ is uniformly distributed over
$G$. -/
theorem map_uniformFintype_pedersenSessionCommitZMod {G : Type*} [CommGroup G] [Fintype G]
    {q m : ℕ} [NeZero q] [NeZero m] {g h : G} (hg : orderOf g = q) (hh : orderOf h = q)
    (hcard : Fintype.card G = q) (f : Fin m → ZMod q) :
    (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenSessionCommitZMod g h f) =
      PMF.uniformFintype G := by
  have hfun : pedersenSessionCommitZMod g h f =
      (pedersenCommitZMod g h (∑ j : Fin m, f j)) ∘ (fun r : Fin m → ZMod q ↦ ∑ j : Fin m, r j) :=
    funext fun r ↦ pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum hg hh f r
  rw [hfun, ← PMF.map_comp, map_uniformFintype_sum_zmod,
    map_uniformFintype_pedersenCommitZMod hh hcard g (∑ j : Fin m, f j)]

/-- Information-theoretic perfect hiding for aggregate session commitments ($m \ge 1$): any two
behavioral feature vectors $f_1, f_2 \in \mathbb{Z}_q^m$ induce identical session commitment
distributions under uniform randomness $r \leftarrow \mathbb{Z}_q^m$. -/
theorem pedersenSessionCommitZMod_perfectly_hiding {G : Type*} [CommGroup G] [Fintype G]
    {q m : ℕ} [NeZero q] [NeZero m] {g h : G} (hg : orderOf g = q) (hh : orderOf h = q)
    (hcard : Fintype.card G = q) (f₁ f₂ : Fin m → ZMod q) :
    (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenSessionCommitZMod g h f₁) =
      (PMF.uniformFintype (Fin m → ZMod q)).map (pedersenSessionCommitZMod g h f₂) := by
  rw [map_uniformFintype_pedersenSessionCommitZMod hg hh hcard f₁,
    map_uniformFintype_pedersenSessionCommitZMod hg hh hcard f₂]

/-- Discrete-logarithm extractor $\log_g h = (f' - f)(r - r')^{-1} \in \mathbb{Z}_q$ computed from
two distinct openings $(f, r)$ and $(f', r')$ of the same Pedersen commitment. -/
def extractDiscreteLog {q : ℕ} (f r f' r' : ZMod q) : ZMod q := (f' - f) * (r - r')⁻¹

/-- Definitional unfolding of `extractDiscreteLog`. -/
lemma extractDiscreteLog_def {q : ℕ} (f r f' r' : ZMod q) :
    extractDiscreteLog f r f' r' = (f' - f) * (r - r')⁻¹ := by rfl

/-- Any two distinct openings $(f, r) \neq (f', r')$ with equal Pedersen commitments
$g^f h^r = g^{f'} h^{r'}$ in a group where $\mathrm{ord}(g) = \mathrm{ord}(h) = q$ must
differ in both their randomness ($r \neq r'$) and their committed feature ($f \neq f'$). -/
theorem randomness_ne_of_pedersenCommitZMod_collision {G : Type*} [CommGroup G] {q : ℕ} [NeZero q]
    {g h : G} (hg : orderOf g = q) (hh : orderOf h = q) {f r f' r' : ZMod q}
    (hne : (f, r) ≠ (f', r'))
    (hcol : pedersenCommitZMod g h f r = pedersenCommitZMod g h f' r') :
    r ≠ r' ∧ f ≠ f' := by
  refine ⟨fun hr ↦ hne (Prod.ext ?_ hr), fun hf ↦ hne (Prod.ext hf ?_)⟩
  · subst hr
    have hpow : g ^ f.val = g ^ f'.val := mul_right_cancel hcol
    have hmod : f.val ≡ f'.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
    rw [hg] at hmod
    apply ZMod.val_injective
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] at hmod
  · subst hf
    exact injective_pedersenCommitZMod_right hh g f hcol

/-- Computational binding reduction to Discrete Logarithm: in a group $G$ with generators $g, h$ of
prime order $q$, any two distinct openings $(f, r) \neq (f', r')$ with
$g^f h^r = g^{f'} h^{r'}$ yield the discrete logarithm $x = \mathrm{extractDiscreteLog}(f, r,
f', r') \in \mathbb{Z}_q$ satisfying $g^x = h$. -/
theorem pow_extractDiscreteLog_eq_of_collision {G : Type*} [CommGroup G] {q : ℕ}
    [Fact (Nat.Prime q)] {g h : G} (hg : orderOf g = q) (hh : orderOf h = q) {f r f' r' : ZMod q}
    (hne : (f, r) ≠ (f', r'))
    (hcol : pedersenCommitZMod g h f r = pedersenCommitZMod g h f' r') :
    g ^ (extractDiscreteLog f r f' r').val = h := by
  have hr_ne : r ≠ r' := (randomness_ne_of_pedersenCommitZMod_collision hg hh hne hcol).1
  have hsub_ne : r - r' ≠ 0 := sub_ne_zero.mpr hr_ne
  have hdiv : h ^ (r - r').val = g ^ (f' - f).val := by
    rw [pedersenCommitZMod_def, pedersenCommitZMod_def] at hcol
    rw [zmod_pow_sub hh, zmod_pow_sub hg, div_eq_mul_inv, div_eq_mul_inv]
    calc h ^ r.val * (h ^ r'.val)⁻¹
      _ = (g ^ f.val)⁻¹ * (g ^ f.val * h ^ r.val) * (h ^ r'.val)⁻¹ := by rw [inv_mul_cancel_left]
      _ = (g ^ f.val)⁻¹ * (g ^ f'.val * h ^ r'.val) * (h ^ r'.val)⁻¹ := by rw [hcol]
      _ = g ^ f'.val * (g ^ f.val)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right, mul_comm]
  rw [extractDiscreteLog, ← zmod_pow_mul hg, ← hdiv, zmod_pow_mul hh,
    mul_inv_cancel₀ hsub_ne, ZMod.val_one, pow_one]

/-- Vector commitment binding reduction: any two distinct feature vectors $f \neq f' \in
\mathbb{Z}_q^m$ with colliding vector commitments under randomness $r, r' \in \mathbb{Z}_q^m$ yield
a coordinate $j \in \{1, \dots, m\}$ from which the discrete logarithm $\log_g h$ is extracted. -/
theorem exists_feature_collision_extractDiscreteLog {G : Type*} [CommGroup G] {q m : ℕ}
    [Fact (Nat.Prime q)] {g h : G} (hg : orderOf g = q) (hh : orderOf h = q)
    {f r f' r' : Fin m → ZMod q} (hne : f ≠ f')
    (hcol : pedersenVectorCommitZMod g h f r = pedersenVectorCommitZMod g h f' r') :
    ∃ j : Fin m, g ^ (extractDiscreteLog (f j) (r j) (f' j) (r' j)).val = h := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨j, pow_extractDiscreteLog_eq_of_collision hg hh
    (fun hpair ↦ hj (congr_arg Prod.fst hpair)) (congr_fun hcol j)⟩

/-- Probability that `adv` outputs distinct openings $(f, r) \neq (f', r') \in \mathbb{Z}_q^2$
with equal Pedersen commitments $g^f h^r = g^{f'} h^{r'}$. -/
noncomputable def pedersenCollisionProb {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ}
    (g h : G) (adv : PMF (ZMod q × ZMod q × ZMod q × ZMod q)) : ℝ :=
  ((adv.map fun t ↦ decide ((t.1, t.2.1) ≠ (t.2.2.1, t.2.2.2) ∧
    pedersenCommitZMod g h t.1 t.2.1 = pedersenCommitZMod g h t.2.2.1 t.2.2.2)) true).toReal

/-- Definitional unfolding of `pedersenCollisionProb`. -/
theorem pedersenCollisionProb_def {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} (g h : G)
    (adv : PMF (ZMod q × ZMod q × ZMod q × ZMod q)) :
    pedersenCollisionProb g h adv =
      ((adv.map fun t ↦ decide ((t.1, t.2.1) ≠ (t.2.2.1, t.2.2.2) ∧
        pedersenCommitZMod g h t.1 t.2.1 = pedersenCommitZMod g h t.2.2.1 t.2.2.2))
          true).toReal := by rfl

/-- Probability that a discrete-logarithm solver distribution `solver` outputs $x \in \mathbb{Z}_q$
satisfying $g^x = h$. -/
noncomputable def discreteLogSuccessProb {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ}
    (g h : G) (solver : PMF (ZMod q)) : ℝ :=
  ((solver.map fun x ↦ decide (g ^ x.val = h)) true).toReal

/-- Definitional unfolding of `discreteLogSuccessProb`. -/
theorem discreteLogSuccessProb_def {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} (g h : G)
    (solver : PMF (ZMod q)) :
    discreteLogSuccessProb g h solver =
      ((solver.map fun x ↦ decide (g ^ x.val = h)) true).toReal := by rfl

/-- Pointwise reduction of Pedersen collision probability to discrete-logarithm success probability
for the extracted solver `extractDiscreteLog` at every security parameter $\lambda$. -/
theorem pedersen_collision_prob_le_dl_prob {G : ℕ → Type*} [∀ lam, CommGroup (G lam)]
    [∀ lam, DecidableEq (G lam)] {q : ℕ → ℕ} [∀ lam, Fact (Nat.Prime (q lam))]
    {g h : ∀ lam, G lam} (hg : ∀ lam, orderOf (g lam) = q lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (adv : (lam : ℕ) → PMF (ZMod (q lam) × ZMod (q lam) × ZMod (q lam) × ZMod (q lam)))
    (lam : ℕ) :
    pedersenCollisionProb (g lam) (h lam) (adv lam) ≤
      discreteLogSuccessProb (g lam) (h lam)
        ((adv lam).map fun t ↦ extractDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rw [pedersenCollisionProb_def, discreteLogSuccessProb_def, PMF.map_comp]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun t ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exfalso
    have hcol : (t.1, t.2.1) ≠ (t.2.2.1, t.2.2.2) ∧
        pedersenCommitZMod (g lam) (h lam) t.1 t.2.1 =
          pedersenCommitZMod (g lam) (h lam) t.2.2.1 t.2.2.2 := of_decide_eq_true h₁.symm
    exact h₂
      (decide_eq_true (pow_extractDiscreteLog_eq_of_collision (hg lam) (hh lam) hcol.1 hcol.2)).symm
  · exact bot_le
  · exact le_rfl

/-- Asymptotic computational binding of Pedersen commitments under discrete-logarithm hardness: if
the extracted solver solves the discrete logarithm with negligible probability, then any adversary
breaks Pedersen binding with negligible probability. -/
theorem pedersen_binding_of_dl_hardness {G : ℕ → Type*} [∀ lam, CommGroup (G lam)]
    [∀ lam, DecidableEq (G lam)] {q : ℕ → ℕ} [∀ lam, Fact (Nat.Prime (q lam))]
    {g h : ∀ lam, G lam} (hg : ∀ lam, orderOf (g lam) = q lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (adv : (lam : ℕ) → PMF (ZMod (q lam) × ZMod (q lam) × ZMod (q lam) × ZMod (q lam)))
    (hdl : Computability.IsNegligible fun lam ↦
      discreteLogSuccessProb (g lam) (h lam)
        ((adv lam).map fun t ↦ extractDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Computability.IsNegligible fun lam ↦ pedersenCollisionProb (g lam) (h lam) (adv lam) := by
  refine hdl.mono ⟨0, fun lam _ ↦ ?_⟩
  have h1 : 0 ≤ pedersenCollisionProb (g lam) (h lam) (adv lam) := by
    rw [pedersenCollisionProb_def]; exact ENNReal.toReal_nonneg
  have h2 : 0 ≤ discreteLogSuccessProb (g lam) (h lam)
      ((adv lam).map fun t ↦ extractDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    rw [discreteLogSuccessProb_def]; exact ENNReal.toReal_nonneg
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  exact pedersen_collision_prob_le_dl_prob hg hh adv lam

/-- Probability that `adv` outputs two distinct behavioral feature vectors $f \neq f' \in
\mathbb{Z}_q^m$ with colliding Pedersen vector commitments under randomness $r, r' \in
\mathbb{Z}_q^m$. -/
noncomputable def pedersenVectorCollisionProb {G : Type*} [CommGroup G] [DecidableEq G]
    {q m : ℕ} (g h : G)
    (adv : PMF ((Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q))) :
    ℝ :=
  ((adv.map fun t ↦ decide (t.1 ≠ t.2.2.1 ∧
    pedersenVectorCommitZMod g h t.1 t.2.1 =
      pedersenVectorCommitZMod g h t.2.2.1 t.2.2.2)) true).toReal

/-- Definitional unfolding of `pedersenVectorCollisionProb`. -/
theorem pedersenVectorCollisionProb_def {G : Type*} [CommGroup G] [DecidableEq G] {q m : ℕ}
    (g h : G)
    (adv : PMF ((Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q))) :
    pedersenVectorCollisionProb g h adv =
      ((adv.map fun t ↦ decide (t.1 ≠ t.2.2.1 ∧
        pedersenVectorCommitZMod g h t.1 t.2.1 =
          pedersenVectorCommitZMod g h t.2.2.1 t.2.2.2)) true).toReal := by rfl

/-- Coordinatewise discrete-logarithm extractor from two colliding behavioral feature vectors
$(f, r)$ and $(f', r')$. -/
noncomputable def extractVectorDiscreteLog {q m : ℕ}
    (f r f' r' : Fin m → ZMod q) : ZMod q := by
  classical
  exact if h : ∃ j : Fin m, f j ≠ f' j then
    let j₀ := h.choose
    extractDiscreteLog (f j₀) (r j₀) (f' j₀) (r' j₀)
  else 0

/-- Pointwise reduction of vector Pedersen commitment collision probability to discrete-logarithm
success probability via `exists_feature_collision_extractDiscreteLog`. -/
theorem pedersenVector_collision_prob_le_dl_prob {G : ℕ → Type*} [∀ lam, CommGroup (G lam)]
    [∀ lam, DecidableEq (G lam)] {q : ℕ → ℕ} [∀ lam, Fact (Nat.Prime (q lam))] {m : ℕ}
    {g h : ∀ lam, G lam} (hg : ∀ lam, orderOf (g lam) = q lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (adv : (lam : ℕ) →
      PMF ((Fin m → ZMod (q lam)) × (Fin m → ZMod (q lam)) ×
        (Fin m → ZMod (q lam)) × (Fin m → ZMod (q lam))))
    (lam : ℕ) :
    pedersenVectorCollisionProb (g lam) (h lam) (adv lam) ≤
      discreteLogSuccessProb (g lam) (h lam)
        ((adv lam).map fun t ↦ extractVectorDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  classical
  rw [pedersenVectorCollisionProb_def, discreteLogSuccessProb_def, PMF.map_comp]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun t ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exfalso
    have hcol : t.1 ≠ t.2.2.1 ∧
        pedersenVectorCommitZMod (g lam) (h lam) t.1 t.2.1 =
          pedersenVectorCommitZMod (g lam) (h lam) t.2.2.1 t.2.2.2 := of_decide_eq_true h₁.symm
    have hex : ∃ j : Fin m, t.1 j ≠ t.2.2.1 j := Function.ne_iff.mp hcol.1
    let j₀ := hex.choose
    have hj₀ : t.1 j₀ ≠ t.2.2.1 j₀ := hex.choose_spec
    have hpow := pow_extractDiscreteLog_eq_of_collision (hg lam) (hh lam)
      (fun hp ↦ hj₀ (congr_arg Prod.fst hp)) (congr_fun hcol.2 j₀)
    have hext : extractVectorDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2 =
        extractDiscreteLog (t.1 j₀) (t.2.1 j₀) (t.2.2.1 j₀) (t.2.2.2 j₀) := by
      simp [extractVectorDiscreteLog, hex, j₀]
    dsimp only [Function.comp_def] at h₂
    rw [hext] at h₂
    exact h₂ (decide_eq_true hpow).symm
  · exact bot_le
  · exact le_rfl

/-- Asymptotic computational binding for $m$-dimensional behavioral feature vector Pedersen
commitments under discrete-logarithm hardness. -/
theorem pedersenVector_binding_of_dl_hardness {G : ℕ → Type*} [∀ lam, CommGroup (G lam)]
    [∀ lam, DecidableEq (G lam)] {q : ℕ → ℕ} [∀ lam, Fact (Nat.Prime (q lam))] {m : ℕ}
    {g h : ∀ lam, G lam} (hg : ∀ lam, orderOf (g lam) = q lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (adv : (lam : ℕ) →
      PMF ((Fin m → ZMod (q lam)) × (Fin m → ZMod (q lam)) ×
        (Fin m → ZMod (q lam)) × (Fin m → ZMod (q lam))))
    (hdl : Computability.IsNegligible fun lam ↦
      discreteLogSuccessProb (g lam) (h lam)
        ((adv lam).map fun t ↦ extractVectorDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Computability.IsNegligible fun lam ↦
      pedersenVectorCollisionProb (g lam) (h lam) (adv lam) := by
  refine hdl.mono ⟨0, fun lam _ ↦ ?_⟩
  have h1 : 0 ≤ pedersenVectorCollisionProb (g lam) (h lam) (adv lam) := by
    rw [pedersenVectorCollisionProb_def]; exact ENNReal.toReal_nonneg
  have h2 : 0 ≤ discreteLogSuccessProb (g lam) (h lam)
      ((adv lam).map fun t ↦ extractVectorDiscreteLog t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    rw [discreteLogSuccessProb_def]; exact ENNReal.toReal_nonneg
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  exact pedersenVector_collision_prob_le_dl_prob hg hh adv lam

/-! ### Section V.B & V.C: Range Proofs and Homomorphic Temporal Ordering Proofs -/

/-- Public population lower bound $a_j = \mu_j - k_\sigma \sigma_j$ (defaulting to $k_\sigma = 3$)
for a behavioral feature with population mean $\mu$ and standard deviation $\sigma$. -/
def populationLowerBound (μ σ : ℝ) (kSigma : ℝ := 3) : ℝ := μ - kSigma * σ

/-- Public population upper bound $b_j = \mu_j + k_\sigma \sigma_j$ (defaulting to $k_\sigma = 3$)
for a behavioral feature with population mean $\mu$ and standard deviation $\sigma$. -/
def populationUpperBound (μ σ : ℝ) (kSigma : ℝ := 3) : ℝ := μ + kSigma * σ

/-- Predicate asserting that a committed behavioral feature $f \in \mathbb{R}$ lies within the
public population interval $[\mu - k_\sigma \sigma, \mu + k_\sigma \sigma]$. -/
def inPopulationRange (μ σ f : ℝ) (kSigma : ℝ := 3) : Prop :=
  populationLowerBound μ σ kSigma ≤ f ∧ f ≤ populationUpperBound μ σ kSigma

/-- Membership in the population range $[\mu - k_\sigma \sigma, \mu + k_\sigma \sigma]$ is
equivalent to the centered deviation bound $|f - \mu| \le k_\sigma \sigma$. -/
theorem inPopulationRange_iff_abs_sub_le (μ σ f : ℝ) (kSigma : ℝ := 3) :
    inPopulationRange μ σ f kSigma ↔ |f - μ| ≤ kSigma * σ := by
  simp only [inPopulationRange, populationLowerBound, populationUpperBound, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Width $b_j - a_j = 2 k_\sigma \sigma_j$ of the population attestation range. -/
theorem populationRangeWidth (μ σ : ℝ) (kSigma : ℝ := 3) :
    populationUpperBound μ σ kSigma - populationLowerBound μ σ kSigma = 2 * kSigma * σ := by
  simp only [populationLowerBound, populationUpperBound]; ring

/-- Number of group elements $2 \lceil \log_2(m \cdot n_{\mathrm{bits}}) \rceil + 4$ in an
aggregated Bulletproof inner-product range proof for $m$ features of $n_{\mathrm{bits}}$ bits. -/
def bulletproofGroupElements (m nBits : ℕ) : ℕ := 2 * Nat.clog 2 (m * nBits) + 4

/-- Definitional unfolding of `bulletproofGroupElements`. -/
lemma bulletproofGroupElements_def (m nBits : ℕ) :
    bulletproofGroupElements m nBits = 2 * Nat.clog 2 (m * nBits) + 4 := by rfl

/-- Monotonicity of aggregated Bulletproof communication complexity in both the feature count $m$
and the bit-width $n_{\mathrm{bits}}$. -/
theorem bulletproofGroupElements_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    bulletproofGroupElements m₁ n₁ ≤ bulletproofGroupElements m₂ n₂ := by
  rw [bulletproofGroupElements_def, bulletproofGroupElements_def]; gcongr

/-- Concrete Bulletproof size for $m = 12$ behavioral features with $16$-bit ranges:
$2 \lceil \log_2(192) \rceil + 4 = 20$ group elements, or $20 \times 32 = 640$ bytes. -/
theorem bulletproofGroupElements_12_16 :
    bulletproofGroupElements 12 16 = 20 ∧ bulletproofGroupElements 12 16 * 32 = 640 := by
  rw [bulletproofGroupElements_def]
  decide

/-- Homomorphic quotient $C_{\Delta_i} = C_{\tau_{i+1}} / C_{\tau_i}$ of consecutive checkpoint
timestamp commitments. -/
def temporalDeltaCommit {G : Type*} [CommGroup G] (C_prev C_curr : G) : G := C_curr / C_prev

/-- Definitional unfolding of `temporalDeltaCommit`. -/
lemma temporalDeltaCommit_def {G : Type*} [CommGroup G] (C_prev C_curr : G) :
    temporalDeltaCommit C_prev C_curr = C_curr / C_prev := by rfl

/-- The homomorphic quotient of consecutive integer-exponent timestamp commitments
$C_{\tau_1} = g^{\tau_1} h^{r_1}$ and $C_{\tau_2} = g^{\tau_2} h^{r_2}$ is a valid Pedersen
commitment to the elapsed inter-checkpoint duration $\Delta = \tau_2 - \tau_1$ with known
randomness $r_2 - r_1$. -/
theorem temporalDeltaCommit_pedersenCommit {G : Type*} [CommGroup G]
    (g h : G) (τ₁ r₁ τ₂ r₂ : ℤ) :
    temporalDeltaCommit (pedersenCommit g h τ₁ r₁) (pedersenCommit g h τ₂ r₂) =
      pedersenCommit g h (τ₂ - τ₁) (r₂ - r₁) :=
  (pedersenCommit_sub g h τ₂ τ₁ r₂ r₁).symm

/-- The homomorphic quotient of consecutive $\mathbb{Z}_q$-exponent timestamp commitments is a
Pedersen commitment to $\tau_2 - \tau_1 \in \mathbb{Z}_q$ with randomness $r_2 - r_1 \in
\mathbb{Z}_q$ when $\mathrm{ord}(g) = \mathrm{ord}(h) = q$. -/
theorem temporalDeltaCommit_pedersenCommitZMod {G : Type*} [CommGroup G] {q : ℕ} [NeZero q]
    {g h : G} (hg : orderOf g = q) (hh : orderOf h = q) (τ₁ r₁ τ₂ r₂ : ZMod q) :
    temporalDeltaCommit (pedersenCommitZMod g h τ₁ r₁) (pedersenCommitZMod g h τ₂ r₂) =
      pedersenCommitZMod g h (τ₂ - τ₁) (r₂ - r₁) :=
  (pedersenCommitZMod_sub hg hh τ₂ τ₁ r₂ r₁).symm

/-- Telescoping product of inter-checkpoint temporal delta commitments across $n$ intervals yields
the Pedersen commitment to the total session duration $\tau_n - \tau_0$ with randomness
$r_n - r_0$. -/
theorem prod_temporalDeltaCommit_eq {G : Type*} [CommGroup G] {n : ℕ}
    (g h : G) (τ r : Fin (n + 1) → ℤ) :
    ∏ i : Fin n,
        temporalDeltaCommit (pedersenCommit g h (τ i.castSucc) (r i.castSucc))
          (pedersenCommit g h (τ i.succ) (r i.succ)) =
      pedersenCommit g h (τ (Fin.last n) - τ 0) (r (Fin.last n) - r 0) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    have hih := ih (fun i ↦ τ i.castSucc) (fun i ↦ r i.castSucc)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [hih]
    simp only [Fin.castSucc_zero, Fin.succ_last, temporalDeltaCommit_pedersenCommit,
      ← pedersenCommit_add]
    congr 1 <;> abel

/-- If every inter-checkpoint duration $\Delta_i = \tau_{i+1} - \tau_i$ is attested within
$[d_{\min}, d_{\max}]$, then the total session duration $\tau_n - \tau_0$ across $n$ intervals lies
in $[n \cdot d_{\min}, n \cdot d_{\max}]$. -/
theorem session_duration_mem_Icc_of_step_bounds {n : ℕ} {d_min d_max : ℤ} {τ : Fin (n + 1) → ℤ}
    (hstep : ∀ i : Fin n, τ i.succ - τ i.castSucc ∈ Set.Icc d_min d_max) :
    τ (Fin.last n) - τ 0 ∈ Set.Icc ((n : ℤ) * d_min) ((n : ℤ) * d_max) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    have hprev := ih (τ := fun i ↦ τ i.castSucc) (fun i ↦ by
      simpa only [Fin.succ_castSucc] using hstep i.castSucc)
    have hlast := hstep (Fin.last n)
    simp only [Set.mem_Icc, Fin.castSucc_zero, Fin.succ_last, Nat.cast_succ,
      add_one_mul] at hprev hlast ⊢
    exact ⟨by linarith [hprev.1, hlast.1], by linarith [hprev.2, hlast.2]⟩

/-! ### Intended-Domain Non-Vacuity Witnesses on a Concrete Prime-Order Group -/

/-- Generator $g = \mathsf{ofAdd}(1)$ of the multiplicative group of order $q = 7$. -/
def exampleGeneratorG : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)

/-- Second independent generator $h = \mathsf{ofAdd}(3) = g^3$ of the multiplicative group of order
$q = 7$. -/
def exampleGeneratorH : Multiplicative (ZMod 7) := Multiplicative.ofAdd (3 : ZMod 7)

/-- The concrete prime-order carrier `Multiplicative (ZMod 7)` has cardinality $7$. -/
theorem card_multiplicative_zmod_seven : Fintype.card (Multiplicative (ZMod 7)) = 7 := by
  rw [Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 7

/-- The generator `exampleGeneratorG` has prime order $7$ in `Multiplicative (ZMod 7)`. -/
theorem orderOf_exampleGeneratorG : orderOf exampleGeneratorG = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- The generator `exampleGeneratorH` has prime order $7$ in `Multiplicative (ZMod 7)`. -/
theorem orderOf_exampleGeneratorH : orderOf exampleGeneratorH = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Concrete instantiation of information-theoretic perfect hiding on `Multiplicative (ZMod 7)`. -/
theorem example_pedersenCommitZMod_perfectly_hiding (f₁ f₂ : ZMod 7) :
    (PMF.uniformFintype (ZMod 7)).map
        (pedersenCommitZMod exampleGeneratorG exampleGeneratorH f₁) =
      (PMF.uniformFintype (ZMod 7)).map
        (pedersenCommitZMod exampleGeneratorG exampleGeneratorH f₂) :=
  pedersenCommitZMod_perfectly_hiding orderOf_exampleGeneratorH card_multiplicative_zmod_seven
    exampleGeneratorG f₁ f₂

/-- Concrete colliding openings $(f, r) = (1, 2)$ and $(f', r') = (4, 1)$ in $\mathbb{Z}_7^2$ under
$h = g^3$ satisfy $g^1 h^2 = g^4 h^1$ and yield the extracted discrete logarithm
$\log_g h = 3 \in \mathbb{Z}_7$ with $g^3 = h$. -/
theorem example_collision_extracts_discreteLog :
    pedersenCommitZMod exampleGeneratorG exampleGeneratorH (1 : ZMod 7) (2 : ZMod 7) =
        pedersenCommitZMod exampleGeneratorG exampleGeneratorH (4 : ZMod 7) (1 : ZMod 7) ∧
      extractDiscreteLog (1 : ZMod 7) 2 4 1 = 3 ∧
      exampleGeneratorG ^ (extractDiscreteLog (1 : ZMod 7) 2 4 1).val = exampleGeneratorH := by
  have hcol : pedersenCommitZMod exampleGeneratorG exampleGeneratorH (1 : ZMod 7) (2 : ZMod 7) =
      pedersenCommitZMod exampleGeneratorG exampleGeneratorH (4 : ZMod 7) (1 : ZMod 7) := by
    decide
  have hne : ((1 : ZMod 7), (2 : ZMod 7)) ≠ (4, 1) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨hcol,
    by rw [extractDiscreteLog, show (2 : ZMod 7) - 1 = 1 from rfl, inv_one, mul_one]; rfl,
    pow_extractDiscreteLog_eq_of_collision orderOf_exampleGeneratorG orderOf_exampleGeneratorH
      hne hcol⟩

end Papers.arxiv_2603_00179
