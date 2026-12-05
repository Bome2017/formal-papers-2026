module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daksh Pandey, "Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields",
arXiv:2604.04833 (v3), https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Preliminaries: Finite Extension Fields and the Legendre PRF

This module formalizes Section 1 (Subsections 1.1–1.3) of Daksh Pandey's *Cryptanalysis of the
Legendre Pseudorandom Function over Extension Fields* (`arXiv:2604.04833v3`,
`main.tex`), establishing the algebraic foundations of the
single-degree ($d = 1$) Legendre pseudorandom function (PRF) over prime fields $\mathbb{F}_p$ and
finite extension fields $\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$.

## Main declarations

- **Extension field $\mathbb{F}_{p^r}$**: `ExtField`, `extGen`, `extFieldAdjoinRootEquiv`,
  `extFieldField`, `extFieldCharP`, `extFieldFintype`, `card_extField`, `extGen_aeval_eq_zero`.
- **Canonical polynomial basis and carry-free coordinates**: `extBasis`, `extBasis_apply`,
  `extCoeff`, `extCoeff_def`, `extCoeff_sum`, `extCoeff_sum_smul`, `extField_sum_repr`,
  `extField_sum_coe_repr`, `extField_sum_smul_repr`, `extField_ext_coeff`,
  `extCoeff_eq_of_eq_sum`, `extCoeff_zero`, `extCoeff_add`, `extCoeff_neg`, `extCoeff_sub`,
  `extCoeff_smul`, `extCoeff_algebraMap`, `extCoeff_coe`, `extCoeff_one`, `extCoeff_extGen`.
- **Generalized Legendre symbol and Euler's criterion**: `genLegendre`, `genLegendre_def`,
  `genLegendre_zero`, `genLegendre_one`, `genLegendre_mul`, `genLegendre_pow`,
  `genLegendre_inv`, `genLegendre_eq_zero_iff`, `genLegendre_eq_one_iff`,
  `genLegendre_eq_one_iff_of_ne_zero`, `genLegendre_eq_neg_one_iff`, `genLegendre_values`,
  `genLegendre_ringEquiv`, `euler_criterion_extField`.
- **Legendre PRF bit and construction**: `prfBit`, `prfBit_def`, `prfBit_zero`,
  `prfBit_eq_zero_iff`, `prfBit_eq_one_iff`, `prfBit_ne_zero_iff`, `prfBit_ringEquiv`,
  `primeLegendrePRF`, `primeLegendrePRF_def`, `legendrePRF`, `legendrePRF_def`,
  `legendrePRF_ringEquiv`, `extFieldDegOneEquiv`, `extFieldDegOneEquiv_apply`,
  `extFieldDegOneEquiv_symm_algebraMap`, `legendrePRF_extField_deg_one`,
  `legendrePRF_extField_deg_one'`.
- **Non-degenerate $\mathbb{F}_9$ witness**: `irreducible_X_sq_add_one_zmod3`,
  `card_extField_F9`, `extGen_F9_not_mem_primeSubfield`,
  `extGen_add_one_F9_not_mem_primeSubfield`, `extCoeff_add_F9_witness`,
  `genLegendre_F9_extGen`, `genLegendre_F9_extGen_add_one`, `legendrePRF_F9_witness`.

## Source correspondence

- `main.tex` (Section 1, `arXiv:2604.04833v3`):
  - Subsection 1.1 ("The Standard Legendre PRF ($d = 1$)"): `primeLegendrePRF`,
    `primeLegendrePRF_def`, `prfBit`.
  - Subsection 1.2 ("Extension Field Construction ($\mathbb{F}_{p^r}$)"): `ExtField`, `extGen`,
    `extFieldAdjoinRootEquiv`, `extFieldField`, `extFieldFintype`, `card_extField`, `extBasis`,
    `extBasis_apply`, `extCoeff`, `extCoeff_def`, `extCoeff_sum`, `extField_sum_repr`,
    `extField_ext_coeff`, `extCoeff_add`, `extCoeff_sub`.
  - Subsection 1.3 ("The Generalized Legendre Symbol"): `genLegendre`, `genLegendre_def`,
    `genLegendre_zero`, `genLegendre_one`, `genLegendre_mul`, `genLegendre_eq_one_iff`,
    `genLegendre_eq_neg_one_iff`, `genLegendre_values`, `euler_criterion_extField`, `prfBit`,
    `prfBit_eq_zero_iff`, `prfBit_eq_one_iff`, `legendrePRF`, `legendrePRF_ringEquiv`,
    `legendrePRF_extField_deg_one`.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

/-! ### 1. Extension Field Construction $\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$ -/

section ExtField

/-- The extension field $\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$ constructed by adjoining a
root of a polynomial $I \in \mathbb{F}_p[x]$. -/
def ExtField (p : ℕ) (I : (ZMod p)[X]) : Type :=
  AdjoinRoot I

/-- The distinguished generator $x = \overline{X} \in \mathbb{F}_p[x]/(I(x))$. -/
noncomputable def extGen (p : ℕ) {I : (ZMod p)[X]} : ExtField p I :=
  AdjoinRoot.root I

/-- `Inhabited` instance on `ExtField p I`. -/
noncomputable scoped instance instInhabitedExtField (p : ℕ) (I : (ZMod p)[X]) :
    Inhabited (ExtField p I) :=
  inferInstanceAs (Inhabited (AdjoinRoot I))

/-- `CommRing` instance on `ExtField p I` inherited from `AdjoinRoot I`. -/
noncomputable scoped instance instCommRingExtField (p : ℕ) (I : (ZMod p)[X]) :
    CommRing (ExtField p I) :=
  inferInstanceAs (CommRing (AdjoinRoot I))

/-- $\mathbb{F}_p$-algebra structure on `ExtField p I` inherited from `AdjoinRoot I`. -/
noncomputable scoped instance instAlgebraExtField (p : ℕ) (I : (ZMod p)[X]) :
    Algebra (ZMod p) (ExtField p I) :=
  inferInstanceAs (Algebra (ZMod p) (AdjoinRoot I))

open scoped Papers.arxiv_2604_04833

/-- Canonical $\mathbb{F}_p$-algebra isomorphism identifying `ExtField p I` with Mathlib's
`AdjoinRoot I`. -/
noncomputable def extFieldAdjoinRootEquiv (p : ℕ) (I : (ZMod p)[X]) :
    ExtField p I ≃ₐ[ZMod p] AdjoinRoot I :=
  AlgEquiv.refl

/-- Coercion from $\mathbb{F}_p$ into `ExtField p I` via `algebraMap`. -/
noncomputable scoped instance instCoeExtField (p : ℕ) (I : (ZMod p)[X]) :
    Coe (ZMod p) (ExtField p I) :=
  ⟨algebraMap (ZMod p) (ExtField p I)⟩

/-- The generator `extGen p` is a root of the defining polynomial `I`. -/
@[simp]
theorem extGen_aeval_eq_zero (p : ℕ) (I : (ZMod p)[X]) :
    Polynomial.aeval (extGen p (I := I)) I = 0 := by
  change Polynomial.aeval (AdjoinRoot.root I) I = 0
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- `Field` instance on `ExtField p I` when $I$ is irreducible over $\mathbb{F}_p$. -/
noncomputable scoped instance instFieldExtField (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] : Field (ExtField p I) :=
  inferInstanceAs (Field (AdjoinRoot I))

/-- `CharP` instance on `ExtField p I` showing $\mathrm{char}(\mathbb{F}_p[x]/(I(x))) = p$. -/
scoped instance instCharPExtField (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] : CharP (ExtField p I) p := by
  have hinj : Function.Injective (algebraMap (ZMod p) (ExtField p I)) :=
    AdjoinRoot.coe_injective' (f := I)
  exact charP_of_injective_algebraMap hinj p

open scoped Papers.arxiv_2604_04833

/-- Explicit `Field` structure on `ExtField p I` from a proof `hI : Irreducible I`. -/
@[instance_reducible]
noncomputable def extFieldField {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    (hI : Irreducible I) : Field (ExtField p I) := by
  have : Fact (Irreducible I) := ⟨hI⟩
  exact inferInstance

/-- Explicit `CharP` instance on `ExtField p I` from `hI : Irreducible I`. -/
theorem extFieldCharP {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    (hI : Irreducible I) : CharP (ExtField p I) p := by
  have : Fact (Irreducible I) := ⟨hI⟩
  exact inferInstance

/-- Canonical power basis $1, x, \dots, x^{r-1}$ of $\mathbb{F}_{p^r}$ over $\mathbb{F}_p$ when
$I$ is irreducible of degree $r$. -/
noncomputable def extBasis {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) : Module.Basis (Fin r) (ZMod p) (ExtField p I) :=
  (AdjoinRoot.powerBasis hI.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim hI.ne_zero).trans hr))

/-- The $i$-th basis vector of `extBasis hI hr` is $x^i$. -/
@[simp]
theorem extBasis_apply {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (i : Fin r) :
    extBasis hI hr i = (extGen p : ExtField p I) ^ (i : ℕ) := by
  change (((AdjoinRoot.powerBasis hI.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim hI.ne_zero).trans hr))) : Fin r → AdjoinRoot I) i =
    AdjoinRoot.root I ^ (i : ℕ)
  rw [Module.Basis.coe_reindex, Function.comp_apply,
    (AdjoinRoot.powerBasis hI.ne_zero).basis_eq_pow]
  rfl

/-- The $i$-th $\mathbb{F}_p$-polynomial coefficient $a_i \in \mathbb{F}_p$ of an element
$A \in \mathbb{F}_{p^r}$ with respect to the power basis $1, x, \dots, x^{r-1}$. -/
noncomputable def extCoeff {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) (i : Fin r) : ZMod p :=
  (extBasis hI hr).repr A i

/-- Unfolding lemma expressing `extCoeff` via the coordinate representation of `extBasis`. -/
theorem extCoeff_def {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) (i : Fin r) :
    extCoeff hI hr A i = (extBasis hI hr).repr A i := by
  rfl

/-- Extracting the $i$-th coefficient of a degree-$< r$ polynomial combination in `ExtField p I`. -/
@[simp]
theorem extCoeff_sum {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (c : Fin r → ZMod p) (i : Fin r) :
    extCoeff hI hr
        (∑ j : Fin r, algebraMap (ZMod p) (ExtField p I) (c j) *
          (extGen p : ExtField p I) ^ (j : ℕ)) i = c i := by
  have hsum :
      (∑ j : Fin r, algebraMap (ZMod p) (ExtField p I) (c j) *
          (extGen p : ExtField p I) ^ (j : ℕ)) =
        ∑ j : Fin r, c j • extBasis hI hr j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extBasis_apply, Algebra.smul_def]
  rw [extCoeff_def, hsum]
  simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- Extracting the $i$-th coefficient of an $\mathbb{F}_p$-linear combination of basis powers. -/
@[simp]
theorem extCoeff_sum_smul {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (c : Fin r → ZMod p) (i : Fin r) :
    extCoeff hI hr (∑ j : Fin r, c j • (extGen p : ExtField p I) ^ (j : ℕ)) i = c i := by
  simp [Algebra.smul_def]

/-- Every element $A \in \mathbb{F}_{p^r}$ expands uniquely in the power basis as
$A = \sum_{i : \mathrm{Fin}\,r} \mathrm{extCoeff}\ A\ i \cdot x^i$. -/
theorem extField_sum_repr {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) :
    A = ∑ i : Fin r, algebraMap (ZMod p) (ExtField p I) (extCoeff hI hr A i) *
      (extGen p : ExtField p I) ^ (i : ℕ) := by
  have hrepr := ((extBasis hI hr).sum_repr A).symm
  refine hrepr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [extBasis_apply, Algebra.smul_def, extCoeff_def]

/-- Coercion form of the power-basis expansion of $A \in \mathbb{F}_{p^r}$. -/
theorem extField_sum_coe_repr {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) :
    A = ∑ i : Fin r, (extCoeff hI hr A i : ExtField p I) * (extGen p : ExtField p I) ^ (i : ℕ) :=
  extField_sum_repr hI hr A

/-- Scalar-multiplication form of the power-basis expansion of $A \in \mathbb{F}_{p^r}$. -/
theorem extField_sum_smul_repr {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) :
    A = ∑ i : Fin r, extCoeff hI hr A i • (extGen p : ExtField p I) ^ (i : ℕ) := by
  simpa [Algebra.smul_def] using extField_sum_repr hI hr A

/-- Extensionality by coordinates: two elements of `ExtField p I` with identical coefficients
in `Fin r` are equal. -/
theorem extField_ext_coeff {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) {A B : ExtField p I}
    (h : ∀ i : Fin r, extCoeff hI hr A i = extCoeff hI hr B i) : A = B := by
  rw [extField_sum_repr hI hr A, extField_sum_repr hI hr B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h i]

/-- Uniqueness of degree-$< r$ polynomial representation in `ExtField p I`. -/
theorem extCoeff_eq_of_eq_sum {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) {A : ExtField p I} {c : Fin r → ZMod p}
    (hA : A = ∑ i : Fin r, (c i : ExtField p I) * (extGen p : ExtField p I) ^ (i : ℕ))
    (i : Fin r) : extCoeff hI hr A i = c i := by
  simp [hA]

@[simp]
theorem extCoeff_zero {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (i : Fin r) :
    extCoeff hI hr 0 i = 0 := by
  simp [extCoeff]

/-- Polynomial addition in `ExtField p I` operates strictly coefficient-wise modulo $p$ with no
carry-over to higher degrees. -/
@[simp]
theorem extCoeff_add {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A B : ExtField p I) (i : Fin r) :
    extCoeff hI hr (A + B) i = extCoeff hI hr A i + extCoeff hI hr B i := by
  simp [extCoeff]

@[simp]
theorem extCoeff_neg {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) (i : Fin r) :
    extCoeff hI hr (-A) i = -extCoeff hI hr A i := by
  simp [extCoeff]

/-- Polynomial subtraction in `ExtField p I` operates strictly coefficient-wise modulo $p$. -/
@[simp]
theorem extCoeff_sub {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (A B : ExtField p I) (i : Fin r) :
    extCoeff hI hr (A - B) i = extCoeff hI hr A i - extCoeff hI hr B i := by
  simp [extCoeff]

@[simp]
theorem extCoeff_smul {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (c : ZMod p) (A : ExtField p I) (i : Fin r) :
    extCoeff hI hr (c • A) i = c * extCoeff hI hr A i := by
  simp [extCoeff]

/-- Coordinates of a base-field scalar $c \in \mathbb{F}_p$ embedded via `algebraMap`. -/
@[simp]
theorem extCoeff_algebraMap {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (c : ZMod p) (i : Fin r) :
    extCoeff hI hr (algebraMap (ZMod p) (ExtField p I) c) i = if i.val = 0 then c else 0 := by
  have hr_pos : 0 < r := hr ▸ hI.natDegree_pos
  have hc : algebraMap (ZMod p) (ExtField p I) c = c • extBasis hI hr ⟨0, hr_pos⟩ := by
    rw [extBasis_apply, Fin.val_mk, pow_zero, Algebra.smul_def, mul_one]
  rw [hc, extCoeff_smul, extCoeff_def, Module.Basis.repr_self]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hr_pos⟩ := Fin.ext hi
    subst hi0
    simp
  · have hi0 : i ≠ ⟨0, hr_pos⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [hi, hi0]

/-- Coordinates of a base-field scalar $c \in \mathbb{F}_p$ coerced into `ExtField p I`. -/
theorem extCoeff_coe {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (c : ZMod p) (i : Fin r) :
    extCoeff hI hr (c : ExtField p I) i = if i.val = 0 then c else 0 :=
  extCoeff_algebraMap hI hr c i

/-- Coordinates of $1 \in \mathbb{F}_{p^r}$ in the power basis. -/
@[simp]
theorem extCoeff_one {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (i : Fin r) :
    extCoeff hI hr 1 i = if i.val = 0 then 1 else 0 := by
  simpa only [map_one] using extCoeff_algebraMap hI hr 1 i

/-- Coordinates of the generator `extGen p` when $1 < r$. -/
@[simp]
theorem extCoeff_extGen {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (hr1 : 1 < r) (i : Fin r) :
    extCoeff hI hr (extGen p) i = if i.val = 1 then 1 else 0 := by
  have hx : (extGen p : ExtField p I) = extBasis hI hr ⟨1, hr1⟩ := by
    rw [extBasis_apply, Fin.val_mk, pow_one]
  rw [hx, extCoeff_def, Module.Basis.repr_self]
  by_cases hi : i.val = 1
  · have hi1 : i = ⟨1, hr1⟩ := Fin.ext hi
    subst hi1
    simp
  · have hi1 : i ≠ ⟨1, hr1⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [hi, hi1]

/-- `Fintype` instance on `ExtField p I` for irreducible `I` over $\mathbb{F}_p$. -/
noncomputable scoped instance instFintypeExtField (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] : Fintype (ExtField p I) :=
  Fintype.ofEquiv (Fin I.natDegree → ZMod p) (extBasis Fact.out rfl).equivFun.toEquiv.symm

open scoped Papers.arxiv_2604_04833

/-- Explicit `Fintype` instance on `ExtField p I` from `hI : Irreducible I` and `hr`. -/
@[instance_reducible]
noncomputable def extFieldFintype {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    (hI : Irreducible I) {r : ℕ} (hr : I.natDegree = r) :
    Fintype (ExtField p I) :=
  Fintype.ofEquiv (Fin r → ZMod p) (extBasis hI hr).equivFun.toEquiv.symm

/-- The cardinality of $\mathbb{F}_{p^r} = \mathbb{F}_p[x]/(I(x))$ is $p^r$. -/
theorem card_extField {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    [Fintype (ExtField p I)] {r : ℕ} (hr : I.natDegree = r) :
    Fintype.card (ExtField p I) = p ^ r := by
  rw [Fintype.card_congr (extBasis hI hr).equivFun.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

end ExtField

/-! ### 2. Generalized Legendre Symbol and Euler's Criterion -/

section GeneralizedLegendre

/-- The generalized Legendre symbol $L(A) \in \{0, 1, -1\}$ on a finite field $F$, defined via the
quadratic character on $F$. -/
noncomputable def genLegendre (F : Type*) [Field F] [Fintype F] (A : F) : ℤ := by
  classical
  exact quadraticChar F A

/-- Unfolding lemma equating `genLegendre F A` with Mathlib's `quadraticChar F A`. -/
theorem genLegendre_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (A : F) :
    genLegendre F A = quadraticChar F A := by
  unfold genLegendre
  obtain rfl := Subsingleton.elim (Classical.decEq F) ‹DecidableEq F›
  rfl

@[simp]
theorem genLegendre_zero (F : Type*) [Field F] [Fintype F] :
    genLegendre F 0 = 0 := by
  classical
  rw [genLegendre_def, quadraticChar_zero]

@[simp]
theorem genLegendre_one (F : Type*) [Field F] [Fintype F] :
    genLegendre F 1 = 1 := by
  classical
  rw [genLegendre_def, map_one]

@[simp]
theorem genLegendre_mul (F : Type*) [Field F] [Fintype F] (A B : F) :
    genLegendre F (A * B) = genLegendre F A * genLegendre F B := by
  classical
  simp only [genLegendre_def, map_mul]

@[simp]
theorem genLegendre_pow (F : Type*) [Field F] [Fintype F] (A : F) (n : ℕ) :
    genLegendre F (A ^ n) = genLegendre F A ^ n := by
  classical
  simp only [genLegendre_def, map_pow]

/-- `genLegendre F A = 0` if and only if $A = 0$. -/
theorem genLegendre_eq_zero_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    genLegendre F A = 0 ↔ A = 0 := by
  classical
  rw [genLegendre_def, quadraticChar_eq_zero_iff]

/-- `genLegendre F A = 1` if and only if $A$ is a nonzero square in $F$. -/
theorem genLegendre_eq_one_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    genLegendre F A = 1 ↔ A ≠ 0 ∧ IsSquare A := by
  classical
  rw [genLegendre_def]
  constructor
  · intro h
    have hA : A ≠ 0 := by
      rintro rfl
      simp at h
    exact ⟨hA, (quadraticChar_one_iff_isSquare hA).mp h⟩
  · rintro ⟨hA, hsq⟩
    exact (quadraticChar_one_iff_isSquare hA).mpr hsq

/-- For nonzero $A \in F$, `genLegendre F A = 1` if and only if $A$ is a square in $F$. -/
theorem genLegendre_eq_one_iff_of_ne_zero {F : Type*} [Field F] [Fintype F] {A : F}
    (hA : A ≠ 0) : genLegendre F A = 1 ↔ IsSquare A :=
  (genLegendre_eq_one_iff F A).trans (and_iff_right hA)

/-- `genLegendre F A = -1` if and only if $A$ is a non-square in $F$. -/
theorem genLegendre_eq_neg_one_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    genLegendre F A = -1 ↔ ¬IsSquare A := by
  classical
  rw [genLegendre_def, quadraticChar_neg_one_iff_not_isSquare]

/-- The generalized Legendre symbol takes values exclusively in $\{0, 1, -1\}$. -/
theorem genLegendre_values (F : Type*) [Field F] [Fintype F] (A : F) :
    genLegendre F A = 0 ∨ genLegendre F A = 1 ∨ genLegendre F A = -1 := by
  classical
  by_cases hA : A = 0
  · left
    rw [hA, genLegendre_zero]
  · right
    rw [genLegendre_def]
    exact quadraticChar_dichotomy hA

/-- Inversion invariance of the generalized Legendre symbol: $L(A^{-1}) = L(A)$ for all
$A \in F$ (with $0^{-1} = 0$). -/
@[simp]
theorem genLegendre_inv (F : Type*) [Field F] [Fintype F] (A : F) :
    genLegendre F A⁻¹ = genLegendre F A := by
  by_cases hA : A = 0
  · simp [hA]
  · have hmul : genLegendre F A⁻¹ * genLegendre F A = 1 := by
      rw [← genLegendre_mul, inv_mul_cancel₀ hA, genLegendre_one]
    rcases genLegendre_values F A with h | h | h
    · exact absurd h ((genLegendre_eq_zero_iff F A).not.mpr hA)
    · rw [h, mul_one] at hmul
      rw [hmul, h]
    · rw [h] at hmul ⊢
      omega

/-- Ring isomorphisms between finite fields preserve the generalized Legendre symbol. -/
@[simp]
theorem genLegendre_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) (A : F₁) :
    genLegendre F₂ (e A) = genLegendre F₁ A := by
  classical
  by_cases hA : A = 0
  · subst hA
    simp
  · have heA : e A ≠ 0 := (map_ne_zero_iff e e.injective).mpr hA
    have hsq : IsSquare (e A) ↔ IsSquare A :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by rw [map_mul, e.apply_symm_apply, ← hy])⟩,
        fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hx, map_mul]⟩⟩
    by_cases hs : IsSquare A
    · rw [(genLegendre_eq_one_iff F₂ (e A)).mpr ⟨heA, hsq.mpr hs⟩,
        (genLegendre_eq_one_iff F₁ A).mpr ⟨hA, hs⟩]
    · rw [(genLegendre_eq_neg_one_iff F₂ (e A)).mpr (mt hsq.mp hs),
        (genLegendre_eq_neg_one_iff F₁ A).mpr hs]

/-- **Euler's Criterion over $\mathbb{F}_{p^r}$**: for an odd prime $p$ and irreducible $I$ of
degree $r$, the generalized Legendre symbol of any $A \in \mathbb{F}_{p^r}$ equals
$A^{(p^r - 1) / 2}$ in $\mathbb{F}_{p^r}$. -/
theorem euler_criterion_extField {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {I : (ZMod p)[X]}
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) (A : ExtField p I) :
    (genLegendre (ExtField p I) A : ExtField p I) = A ^ ((p ^ r - 1) / 2) := by
  classical
  have hchar : ringChar (ExtField p I) ≠ 2 := by
    rw [ringChar.eq (ExtField p I) p]
    exact hp2
  have hodd : Odd (p ^ r) := ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
  have hdiv : Fintype.card (ExtField p I) / 2 = (p ^ r - 1) / 2 := by
    rw [card_extField Fact.out hr]
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [genLegendre_def, ← hdiv]
  exact quadraticChar_eq_pow_of_char_ne_two' hchar A

end GeneralizedLegendre

/-! ### 3. Legendre PRF Bit and Construction -/

section LegendrePRFDef

/-- Binary output mapping of the Legendre PRF: maps $-1$ (quadratic non-residue) to
$1 \in \mathrm{Fin}\,2$ and $\{0, 1\}$ (zero or quadratic residue) to $0 \in \mathrm{Fin}\,2$. -/
noncomputable def prfBit (F : Type*) [Field F] [Fintype F] (A : F) : Fin 2 :=
  if genLegendre F A = -1 then 1 else 0

/-- Defining piecewise formula for `prfBit`. -/
theorem prfBit_def (F : Type*) [Field F] [Fintype F] (A : F) :
    prfBit F A = if genLegendre F A = -1 then 1 else 0 := by
  rfl

@[simp]
theorem prfBit_zero (F : Type*) [Field F] [Fintype F] :
    prfBit F 0 = 0 := by
  simp [prfBit]

/-- `prfBit F A = 0` if and only if $L(A) \in \{0, 1\}$. -/
theorem prfBit_eq_zero_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    prfBit F A = 0 ↔ genLegendre F A = 0 ∨ genLegendre F A = 1 := by
  rw [prfBit_def]
  rcases genLegendre_values F A with h | h | h <;> simp [h]

/-- `prfBit F A = 1` if and only if $L(A) = -1$. -/
theorem prfBit_eq_one_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    prfBit F A = 1 ↔ genLegendre F A = -1 := by
  rw [prfBit_def]
  split_ifs with h <;> simp [h]

/-- `prfBit F A ≠ 0` if and only if `prfBit F A = 1`. -/
theorem prfBit_ne_zero_iff (F : Type*) [Field F] [Fintype F] (A : F) :
    prfBit F A ≠ 0 ↔ prfBit F A = 1 := by
  omega

/-- Ring isomorphisms between finite fields preserve `prfBit`. -/
@[simp]
theorem prfBit_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) (A : F₁) :
    prfBit F₂ (e A) = prfBit F₁ A := by
  simp [prfBit_def]

/-- The single-degree ($d = 1$) Legendre PRF over the prime field $\mathbb{F}_p$:
$L_K(x) = \mathrm{PRF}(x + K)$. -/
noncomputable def primeLegendrePRF (p : ℕ) [Fact p.Prime] (K x : ZMod p) : Fin 2 :=
  prfBit (ZMod p) (x + K)

/-- Unfolding lemma for `primeLegendrePRF`. -/
theorem primeLegendrePRF_def (p : ℕ) [Fact p.Prime] (K x : ZMod p) :
    primeLegendrePRF p K x = prfBit (ZMod p) (x + K) := by
  rfl

/-- The single-degree ($d = 1$) Legendre PRF over a finite field $F$ with secret key $K \in F$
and input $A \in F$: $\mathrm{PRF}_K(A) = \mathrm{PRF}(A + K)$. -/
noncomputable def legendrePRF (F : Type*) [Field F] [Fintype F] (K A : F) : Fin 2 :=
  prfBit F (A + K)

/-- Unfolding lemma for `legendrePRF`. -/
theorem legendrePRF_def (F : Type*) [Field F] [Fintype F] (K A : F) :
    legendrePRF F K A = prfBit F (A + K) := by
  rfl

/-- Ring-isomorphism invariance of the single-degree Legendre PRF. -/
@[simp]
theorem legendrePRF_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) (K A : F₁) :
    legendrePRF F₂ (e K) (e A) = legendrePRF F₁ K A := by
  simp only [legendrePRF_def, ← map_add, prfBit_ringEquiv]

/-- Canonical ring isomorphism $\mathbb{F}_p \simeq+* \mathbb{F}_p[x]/(I(x))$ when $\deg(I) = 1$. -/
noncomputable def extFieldDegOneEquiv {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (hr : I.natDegree = 1) : ZMod p ≃+* ExtField p I := by
  refine RingEquiv.ofBijective (algebraMap (ZMod p) (ExtField p I)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨RingHom.injective _, ?_⟩
  rw [ZMod.card, card_extField Fact.out hr, pow_one]

@[simp]
theorem extFieldDegOneEquiv_apply {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (hr : I.natDegree = 1) (x : ZMod p) :
    extFieldDegOneEquiv I hr x = algebraMap (ZMod p) (ExtField p I) x := by
  rfl

@[simp]
theorem extFieldDegOneEquiv_symm_algebraMap {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (hr : I.natDegree = 1) (x : ZMod p) :
    (extFieldDegOneEquiv I hr).symm (algebraMap (ZMod p) (ExtField p I) x) = x :=
  (extFieldDegOneEquiv I hr).symm_apply_apply x

/-- When $r = 1$, `legendrePRF` over `ExtField p I` specializes to `primeLegendrePRF p`. -/
theorem legendrePRF_extField_deg_one {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (hr : I.natDegree = 1) (K x : ZMod p) :
    legendrePRF (ExtField p I) (algebraMap (ZMod p) (ExtField p I) K)
      (algebraMap (ZMod p) (ExtField p I) x) = primeLegendrePRF p K x := by
  rw [← extFieldDegOneEquiv_apply I hr K, ← extFieldDegOneEquiv_apply I hr x,
    legendrePRF_ringEquiv, primeLegendrePRF_def, legendrePRF_def]

/-- Coordinate-pulled-back form of the $r = 1$ specialization from `ExtField p I` to
`primeLegendrePRF p`. -/
theorem legendrePRF_extField_deg_one' {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (hr : I.natDegree = 1) (K A : ExtField p I) :
    legendrePRF (ExtField p I) K A =
      primeLegendrePRF p ((extFieldDegOneEquiv I hr).symm K)
        ((extFieldDegOneEquiv I hr).symm A) := by
  have h := (legendrePRF_ringEquiv (extFieldDegOneEquiv I hr).symm K A).symm
  simpa [primeLegendrePRF_def, legendrePRF_def] using h

end LegendrePRFDef

/-! ### 4. Non-Degenerate Intended-Domain Witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ -/

section WitnessF9

/-- The polynomial $x^2 + 1$ is irreducible over $\mathbb{F}_3$. -/
theorem irreducible_X_sq_add_one_zmod3 :
    Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
      compute_degree!
    simp [hdeg]
  · intro x hx
    rw [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> revert hx <;> decide

/-- Scoped `Fact` witness that $x^2 + 1$ is irreducible over $\mathbb{F}_3$. -/
scoped instance instFactIrreducibleXSqAddOneZMod3 :
    Fact (Irreducible (X ^ 2 + 1 : (ZMod 3)[X])) :=
  ⟨irreducible_X_sq_add_one_zmod3⟩

/-- The polynomial $x^2 + 1 \in \mathbb{F}_3[x]$ has degree $2$. -/
theorem natDegree_X_sq_add_one_zmod3 :
    (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
  compute_degree!

/-- The extension field $\mathbb{F}_3[x]/(x^2 + 1)$ has cardinality $9 = 3^2$. -/
theorem card_extField_F9 :
    Fintype.card (ExtField 3 (X ^ 2 + 1)) = 9 := by
  simpa using card_extField irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3

/-- The generator `extGen 3` of $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ does not lie in the
prime subfield $\mathbb{F}_3$. -/
theorem extGen_F9_not_mem_primeSubfield :
    (extGen 3 : ExtField 3 (X ^ 2 + 1)) ∉
      Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) := by
  rintro ⟨c, hc⟩
  have h1 : extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
      (extGen 3 : ExtField 3 (X ^ 2 + 1)) ⟨1, by omega⟩ = 1 := by
    rw [extCoeff_extGen irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
      (by omega)]
    simp
  have h2 : extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
      (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) c) ⟨1, by omega⟩ = 0 := by
    rw [extCoeff_algebraMap]
    simp
  rw [← hc, h2] at h1
  exact zero_ne_one h1

/-- The element `extGen 3 + 1` of $\mathbb{F}_9$ does not lie in the prime subfield
$\mathbb{F}_3$. -/
theorem extGen_add_one_F9_not_mem_primeSubfield :
    (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ∉
      Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) := by
  rintro ⟨c, hc⟩
  apply extGen_F9_not_mem_primeSubfield
  refine ⟨c - 1, ?_⟩
  rw [map_sub, map_one, hc, add_sub_cancel_right]

/-- Witness of carry-free polynomial addition in $\mathbb{F}_9$: adding $2x + 2$ and $x + 2$
gives degree-$0$ coefficient $2 + 2 = 1$ and degree-$1$ coefficient $2 + 1 = 0$ in
$\mathbb{F}_3$. -/
theorem extCoeff_add_F9_witness :
    let A : ExtField 3 (X ^ 2 + 1) :=
      (2 : ZMod 3) • (extGen 3 : ExtField 3 (X ^ 2 + 1)) +
        ((2 : ZMod 3) : ExtField 3 (X ^ 2 + 1))
    let B : ExtField 3 (X ^ 2 + 1) :=
      (extGen 3 : ExtField 3 (X ^ 2 + 1)) + ((2 : ZMod 3) : ExtField 3 (X ^ 2 + 1))
    extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
        (A + B) ⟨0, by omega⟩ = (1 : ZMod 3) ∧
      extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
        (A + B) ⟨1, by omega⟩ = (0 : ZMod 3) := by
  intro A B
  have h12 : (1 : ℕ) < 2 := by omega
  simp only [A, B, extCoeff_add, extCoeff_smul,
    extCoeff_extGen irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 h12,
    extCoeff_coe]
  decide

private theorem extGen_F9_sq :
    (extGen 3 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -1 := by
  have h := extGen_aeval_eq_zero 3 (X ^ 2 + 1 : (ZMod 3)[X])
  simp only [map_add, map_pow, aeval_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- In $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$, the generator $x$ satisfies $x^4 = 1$, so by
Euler's criterion its generalized Legendre symbol is $+1$. -/
theorem genLegendre_F9_extGen :
    genLegendre (ExtField 3 (X ^ 2 + 1)) (extGen 3) = 1 := by
  have heuler := euler_criterion_extField (p := 3) (by decide)
    natDegree_X_sq_add_one_zmod3 (extGen 3)
  have hpow : (extGen 3 : ExtField 3 (X ^ 2 + 1)) ^ ((3 ^ 2 - 1) / 2) = 1 := by
    rw [show (3 ^ 2 - 1) / 2 = 2 * 2 by decide, pow_mul, extGen_F9_sq]
    norm_num
  rw [hpow] at heuler
  have hchar : ringChar (ExtField 3 (X ^ 2 + 1)) ≠ 2 := by
    rw [ringChar.eq (ExtField 3 (X ^ 2 + 1)) 3]
    decide
  rcases genLegendre_values (ExtField 3 (X ^ 2 + 1)) (extGen 3) with h | h | h
  · rw [h, Int.cast_zero] at heuler
    exact absurd heuler.symm one_ne_zero
  · exact h
  · rw [h, Int.cast_neg, Int.cast_one] at heuler
    exact absurd heuler (Ring.neg_one_ne_one_of_char_ne_two hchar)

/-- In $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$, the element $x + 1$ satisfies $(x + 1)^4 = -1$,
so by Euler's criterion its generalized Legendre symbol is $-1$. -/
theorem genLegendre_F9_extGen_add_one :
    genLegendre (ExtField 3 (X ^ 2 + 1)) (extGen 3 + 1) = -1 := by
  have heuler := euler_criterion_extField (p := 3) (by decide)
    natDegree_X_sq_add_one_zmod3 (extGen 3 + 1)
  have h3 : (3 : ExtField 3 (X ^ 2 + 1)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ExtField 3 (X ^ 2 + 1)) 3
  have hsq : (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -(extGen 3) := by
    calc (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 2
        = (extGen 3) ^ 2 + 2 * extGen 3 + 1 := by ring
      _ = -1 + 2 * extGen 3 + 1 := by rw [extGen_F9_sq]
      _ = (3 : ExtField 3 (X ^ 2 + 1)) * extGen 3 - extGen 3 := by ring
      _ = -(extGen 3) := by rw [h3, zero_mul, zero_sub]
  have hpow : (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ ((3 ^ 2 - 1) / 2) = -1 := by
    rw [show (3 ^ 2 - 1) / 2 = 2 * 2 by decide, pow_mul, hsq, neg_sq, extGen_F9_sq]
  rw [hpow] at heuler
  have hchar : ringChar (ExtField 3 (X ^ 2 + 1)) ≠ 2 := by
    rw [ringChar.eq (ExtField 3 (X ^ 2 + 1)) 3]
    decide
  rcases genLegendre_values (ExtField 3 (X ^ 2 + 1)) (extGen 3 + 1) with h | h | h
  · rw [h, Int.cast_zero] at heuler
    exact absurd heuler.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [h, Int.cast_one] at heuler
    exact absurd heuler.symm (Ring.neg_one_ne_one_of_char_ne_two hchar)
  · exact h

/-- Concrete evaluation of `legendrePRF` on genuine non-prime-field elements `extGen 3` and
`extGen 3 + 1` in $\mathbb{F}_9$: with key $0$ on input `extGen 3` the PRF outputs `0`, and with
key `extGen 3` on input $1$ (or key $1$ on input `extGen 3`) it outputs `1`. -/
theorem legendrePRF_F9_witness :
    legendrePRF (ExtField 3 (X ^ 2 + 1)) 0 (extGen 3) = 0 ∧
      legendrePRF (ExtField 3 (X ^ 2 + 1)) 1 (extGen 3) = 1 ∧
      legendrePRF (ExtField 3 (X ^ 2 + 1)) (extGen 3) 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [legendrePRF_def, add_zero, prfBit_eq_zero_iff]
    right
    exact genLegendre_F9_extGen
  · rw [legendrePRF_def, prfBit_eq_one_iff]
    exact genLegendre_F9_extGen_add_one
  · rw [legendrePRF_def, add_comm (1 : ExtField 3 (X ^ 2 + 1)) (extGen 3), prfBit_eq_one_iff]
    exact genLegendre_F9_extGen_add_one

end WitnessF9

end Papers.arxiv_2604_04833
