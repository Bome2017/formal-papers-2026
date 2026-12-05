module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hydra Maps, String Formalism, and Numen Functional Equations

Core definitions and algebraic foundations from Sections 5 and 6 of Maxwell C. Siegel,
*The Hydra Map and Numen Formalisms for Collatz-Type Problems* (`arXiv:2601.17030v4`).

## Main declarations

- `AffMap`: the group $\mathrm{Aff}_{\mathbb{F}}(K)$ of invertible affine $\mathbb{F}$-linear maps
  $z \mapsto r(z) + c$ on $K$, together with scalar ($K$-linear) branches `AffMap.ofScalar`.
- `PreHydra`, `HydraMap`: pre-Hydra data and $\Lambda$-Hydra maps $H : R \to R$ on a Dedekind
  domain $R$ with fraction field $K$ over a base field $F$, together with `IsIntegral`, `IsProper`,
  and `IsCentered`.
- `shortenedCollatz`, `classicCollatz`: concrete instantiations on $\mathbb{Z} \subset \mathbb{Q}$
  verifying that the shortened Collatz map $T_3$ is proper, centered, and integral while the
  classic Collatz map $C$ is not integral.
- `compSeq`, `multSeq`, `numenList`: composition sequences $H_{\mathbf{j}}$, multiplier maps
  $M_H(\mathbf{j})$, and string numens $X_H(\mathbf{j}) = H_{\mathbf{j}}(0)$, with the
  concatenation identities (`multSeq_append`, `numenList_append`).
- `digSum`, `digSumSetoid`, `digSumQuotEquiv`: base-$p$ digit sum bijection
  $\Sigma_p^* / {\sim} \simeq \mathbb{N}$.
- `numenFinList_eq_of_digSum_eq`, `numenNat`: descent of $X_H$ to $\mathbb{N}$ for centered Hydras.
- `numenFunctionalEqEquiv`: bijective correspondence between solutions
  $X_H : \mathbb{N} \to K$ to $X_H(pn + j) = r_j(X_H(n)) + c_j$ and
  $\{z \in K \mid (1 - r_0)(z) = c_0\}$, including the unique solution when $H$ is proper.

## Source correspondence

- Section 5 (`sec:Hydra-Maps`): Definitions of $\mathrm{Aff}_{\mathbb{F}} K$, pre-Hydra,
  $\Lambda$-Hydra map (`eq:Hydra`), Integral, Proper, Centered, and examples $C$ and $T_3$.
- Section 6 (`sec:The-Numen-of`): String formalism, `eq:stringmap`, concatenation proposition,
  `eq:DigSum`, `prop:~ equivalence relation`, centered well-definedness, and
  `prop:functional equations` (`eq:X_H functional equation on N_0`).

## Formalization notes

In the definition of a $\Lambda$-Hydra map (`Hydra_Map_Formalism.tex:844`, `arXiv:2601.17030v4`),
the domain of the integrality condition "$r_j z + c_j \in \mathcal{O}_K$" is written as "for all
$z \in \mathcal{O}_K$"; as confirmed by the subsequent definition of integrality and the shortened
Collatz example $T_3$ (witnessed by `HydraMap.shortenedCollatz_branch_zero_not_all_int`), this
condition is meant for $z$ in the coset $j + \Lambda$, which is how `HydraMap.maps_coset` states
it.
-/

public section

namespace Papers.arxiv_2601_17030

/-! ### Invertible Affine Linear Maps -/

/-- An invertible affine `F`-linear map `z ↦ linear z + shift` on `K`. -/
@[ext]
structure AffMap (F : Type*) [Field F] (K : Type*) [Field K] [Algebra F K] where
  /-- The invertible `F`-linear part `r ∈ End_F^×(K)`. -/
  linear : K ≃ₗ[F] K
  /-- The translation constant `c ∈ K`. -/
  shift : K

namespace AffMap

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]

/-- Evaluation of an affine map `f = (r, c)` at `z ∈ K`, given by `r z + c`. -/
def eval (f : AffMap F K) (z : K) : K :=
  f.linear z + f.shift

lemma eval_def (f : AffMap F K) (z : K) : f.eval z = f.linear z + f.shift := by
  rfl

instance instCoeFun : CoeFun (AffMap F K) (fun _ ↦ K → K) :=
  ⟨AffMap.eval⟩

@[simp]
lemma coe_mk (r : K ≃ₗ[F] K) (c : K) (z : K) :
    (AffMap.mk r c : AffMap F K) z = r z + c := by
  rfl

@[simp]
lemma eval_zero (f : AffMap F K) : f 0 = f.shift := by
  change f.linear 0 + f.shift = f.shift
  simp

/-- Identity affine map `z ↦ z`. -/
def idMap : AffMap F K :=
  ⟨LinearEquiv.refl F K, 0⟩

/-- Composition of two affine maps `(r₁, c₁) ∘ (r₂, c₂) = (r₁ ∘ r₂, r₁(c₂) + c₁)`. -/
def comp (f g : AffMap F K) : AffMap F K :=
  ⟨g.linear.trans f.linear, f.linear g.shift + f.shift⟩

/-- Inverse of an affine map `(r, c)⁻¹ = (r⁻¹, -r⁻¹(c))`. -/
def invMap (f : AffMap F K) : AffMap F K :=
  ⟨f.linear.symm, -f.linear.symm f.shift⟩

instance instGroup : Group (AffMap F K) where
  one := idMap
  mul := comp
  inv := invMap
  mul_assoc f g h := by
    apply AffMap.ext
    · ext x
      rfl
    · change f.linear (g.linear h.shift) + (f.linear g.shift + f.shift) =
        f.linear (g.linear h.shift + g.shift) + f.shift
      rw [map_add, add_assoc]
  one_mul f := by
    apply AffMap.ext
    · ext x
      rfl
    · change f.shift + 0 = f.shift
      simp
  mul_one f := by
    apply AffMap.ext
    · ext x
      rfl
    · change f.linear 0 + f.shift = f.shift
      simp
  inv_mul_cancel f := by
    apply AffMap.ext
    · ext x
      exact f.linear.symm_apply_apply x
    · change f.linear.symm f.shift + -f.linear.symm f.shift = 0
      simp

@[simp]
lemma one_linear : (1 : AffMap F K).linear = LinearEquiv.refl F K := by
  rfl

@[simp]
lemma one_shift : (1 : AffMap F K).shift = 0 := by
  rfl

@[simp]
lemma one_apply (z : K) : (1 : AffMap F K) z = z := by
  change (LinearEquiv.refl F K) z + 0 = z
  simp

@[simp]
lemma mul_linear (f g : AffMap F K) : (f * g).linear = g.linear.trans f.linear := by
  rfl

@[simp]
lemma mul_shift (f g : AffMap F K) : (f * g).shift = f.linear g.shift + f.shift := by
  rfl

@[simp]
lemma mul_apply (f g : AffMap F K) (z : K) : (f * g) z = f (g z) := by
  change f.linear (g.linear z) + (f.linear g.shift + f.shift) =
    f.linear (g.linear z + g.shift) + f.shift
  rw [map_add, add_assoc]

@[simp]
lemma inv_linear (f : AffMap F K) : f⁻¹.linear = f.linear.symm := by
  rfl

@[simp]
lemma inv_shift (f : AffMap F K) : f⁻¹.shift = -f.linear.symm f.shift := by
  rfl

@[simp]
lemma inv_apply_apply (f : AffMap F K) (z : K) : f⁻¹ (f z) = z := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

@[simp]
lemma apply_inv_apply (f : AffMap F K) (z : K) : f (f⁻¹ z) = z := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

lemma bijective (f : AffMap F K) : Function.Bijective (fun z : K ↦ f z) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ f⁻¹ z, f.inv_apply_apply, f.apply_inv_apply⟩

lemma injective (f : AffMap F K) : Function.Injective (fun z : K ↦ f z) :=
  f.bijective.injective

/-- Construct a `K`-linear (scalar) affine map `z ↦ a * z + c` from a unit `a : Kˣ`. -/
def ofScalar (a : Kˣ) (c : K) : AffMap F K where
  linear :=
    { toFun := fun z ↦ (a : K) * z
      map_add' := fun x y ↦ mul_add (a : K) x y
      map_smul' := fun r x ↦ by
        simp [Algebra.smul_def, mul_left_comm]
      invFun := fun z ↦ (a⁻¹ : Kˣ) * z
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp }
  shift := c

@[simp]
lemma ofScalar_linear_apply (a : Kˣ) (c z : K) :
    (ofScalar (F := F) a c).linear z = (a : K) * z := by
  rfl

@[simp]
lemma ofScalar_shift (a : Kˣ) (c : K) : (ofScalar (F := F) a c).shift = c := by
  rfl

@[simp]
lemma ofScalar_apply (a : Kˣ) (c z : K) :
    (ofScalar (F := F) a c) z = (a : K) * z + c := by
  rfl

/-- Predicate asserting that an affine map's linear part is multiplication by a scalar `a ∈ Kˣ`. -/
def IsScalar (f : AffMap F K) : Prop :=
  ∃ a : Kˣ, ∀ z : K, f.linear z = (a : K) * z

lemma isScalar_ofScalar (a : Kˣ) (c : K) : (ofScalar (F := F) a c).IsScalar :=
  ⟨a, fun _ ↦ rfl⟩

lemma isScalar_one : (1 : AffMap F K).IsScalar :=
  ⟨1, fun z ↦ by simp⟩

lemma isScalar_mul {f g : AffMap F K} (hf : f.IsScalar) (hg : g.IsScalar) :
    (f * g).IsScalar := by
  rcases hf with ⟨a, ha⟩
  rcases hg with ⟨b, hb⟩
  refine ⟨a * b, fun z ↦ ?_⟩
  simp [ha, hb, mul_assoc]

end AffMap

/-! ### Pre-Hydra and Hydra Maps -/

/-- A pre-Hydra on a Dedekind domain `R` with fraction field `K` over a base field `F` and
underlying ideal `Λ ⊂ R`: proof that `Λ` is proper and nonzero together with an affine branch
`(r_j, c_j) ∈ Aff_F(K)` for each coset `j ∈ R ⧸ Λ`. -/
structure PreHydra (F : Type*) [Field F] (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K] (Λ : Ideal R) where
  /-- `Λ` is nonzero. -/
  ideal_ne_bot : Λ ≠ ⊥
  /-- `Λ` is proper. -/
  ideal_ne_top : Λ ≠ ⊤
  /-- The affine branch assigned to each coset `j ∈ R ⧸ Λ`. -/
  branch : (R ⧸ Λ) → AffMap F K

/-- A `Λ`-Hydra map on `R`: a pre-Hydra whose `j`-th branch maps the coset `j + Λ` into `R`. -/
structure HydraMap (F : Type*) [Field F] (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K] (Λ : Ideal R) extends
    PreHydra F R K Λ where
  /-- Each branch maps its assigned coset of `Λ` back into `R`. -/
  maps_coset : ∀ (j : R ⧸ Λ) (z : R), Ideal.Quotient.mk Λ z = j →
    ∃ w : R, algebraMap R K w = branch j (algebraMap R K z)

/-! ### Base-`p` Digit Sums and Equivalence Relation `~` -/

section DigitSums

/-- Base-`p` digit sum `DigSum_p((d_0, ..., d_{k-1})) = ∑_{n=0}^{k-1} d_n p^n`. -/
def digSum {p : ℕ} : List (Fin p) → ℕ
  | [] => 0
  | d :: ds => d.val + p * digSum ds

@[simp]
lemma digSum_nil {p : ℕ} : digSum (p := p) [] = 0 := by
  rfl

@[simp]
lemma digSum_cons {p : ℕ} (d : Fin p) (ds : List (Fin p)) :
    digSum (d :: ds) = d.val + p * digSum ds := by
  rfl

lemma digSum_append {p : ℕ} (i j : List (Fin p)) :
    digSum (i ++ j) = digSum i + p ^ i.length * digSum j := by
  induction i with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, digSum_cons, ih, List.length_cons, pow_succ']
    ring

/-- Explicit formula `DigSum_p(j) = ∑_{n=0}^{|j|-1} j_n p^n` matching `eq:DigSum`. -/
lemma digSum_eq_sum {p : ℕ} (js : List (Fin p)) :
    digSum js = ∑ n : Fin js.length, (js.get n).val * p ^ n.val := by
  induction js with
  | nil => simp
  | cons d ds ih =>
    rw [digSum_cons, ih]
    symm
    change ∑ n : Fin (ds.length + 1), ((d :: ds).get n).val * p ^ n.val =
      d.val + p * ∑ n : Fin ds.length, (ds.get n).val * p ^ n.val
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, pow_zero, mul_one,
      List.getElem_cons_succ, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Canonical base-`p` digit expansion (little-endian, no trailing zeros) of `n : ℕ`. -/
def ofNatDigits {p : ℕ} (hp : 2 ≤ p) : ℕ → List (Fin p)
  | 0 => []
  | n + 1 =>
    have hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    ⟨(n + 1) % p, Nat.mod_lt _ (by omega)⟩ :: ofNatDigits hp ((n + 1) / p)
termination_by n => n

@[simp]
lemma ofNatDigits_zero {p : ℕ} (hp : 2 ≤ p) : ofNatDigits hp 0 = [] := by
  rw [ofNatDigits]

lemma ofNatDigits_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 0 < n) :
    ofNatDigits hp n = ⟨n % p, Nat.mod_lt _ (by omega)⟩ :: ofNatDigits hp (n / p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [ofNatDigits]

@[simp]
lemma digSum_ofNatDigits {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    digSum (ofNatDigits hp n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ofNatDigits_pos hp hn, digSum_cons, ih _ (Nat.div_lt_self hn (by omega))]
      have h := Nat.mod_add_div n p
      linarith

lemma digSum_surjective {p : ℕ} (hp : 2 ≤ p) : Function.Surjective (digSum (p := p)) :=
  fun n ↦ ⟨ofNatDigits hp n, digSum_ofNatDigits hp n⟩

/-- The equivalence relation `~` on `Σ_p^*` identifying strings with the same `DigSum_p`. -/
def digSumSetoid (p : ℕ) : Setoid (List (Fin p)) where
  r i j := digSum i = digSum j
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma digSumSetoid_r_iff {p : ℕ} (i j : List (Fin p)) :
    (digSumSetoid p).r i j ↔ digSum i = digSum j := by
  rfl

/-- Proposition (`prop:~ equivalence relation`): `DigSum_p` induces a bijection
`Σ_p^* / ~ ≃ ℕ` for any integer `p ≥ 2`. -/
noncomputable def digSumQuotEquiv {p : ℕ} (hp : 2 ≤ p) : Quotient (digSumSetoid p) ≃ ℕ :=
  Equiv.ofBijective
    (Quotient.lift (digSum (p := p)) fun _ _ h ↦ h)
    ⟨by
      intro x y hxy
      induction x using Quotient.inductionOn'
      induction y using Quotient.inductionOn'
      exact Quotient.sound hxy,
     fun n ↦ ⟨Quotient.mk (digSumSetoid p) (ofNatDigits hp n), digSum_ofNatDigits hp n⟩⟩

@[simp]
lemma digSumQuotEquiv_mk {p : ℕ} (hp : 2 ≤ p) (js : List (Fin p)) :
    digSumQuotEquiv hp (Quotient.mk (digSumSetoid p) js) = digSum js := by
  rfl

@[simp]
lemma digSumQuotEquiv_symm_apply {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (digSumQuotEquiv hp).symm n = Quotient.mk (digSumSetoid p) (ofNatDigits hp n) := by
  apply (digSumQuotEquiv hp).injective
  simp

end DigitSums

/-! ### Coset Enumerations -/

/-- Enumeration `β : (R ⧸ Λ) ≃ Fin p` mapping the zero coset `0` to `0 : Fin p`, with `2 ≤ p`. -/
structure CosetEnum (R : Type*) [CommRing R] (Λ : Ideal R) (p : ℕ) where
  /-- `p = |R / Λ| ≥ 2`. -/
  two_le : 2 ≤ p
  /-- The bijection `β : R / Λ ≃ Fin p`. -/
  equiv : (R ⧸ Λ) ≃ Fin p
  /-- `β(0) = 0`. -/
  map_zero : equiv 0 = ⟨0, by omega⟩

namespace CosetEnum

variable {R : Type*} [CommRing R] {Λ : Ideal R} {p : ℕ}

lemma zero_pos (β : CosetEnum R Λ p) : 0 < p := by
  have := β.two_le; omega

/-- The zero element `0 : Fin p` for a coset enumeration. -/
def zeroFin (β : CosetEnum R Λ p) : Fin p :=
  ⟨0, β.zero_pos⟩

@[simp]
lemma zeroFin_val (β : CosetEnum R Λ p) : β.zeroFin.val = 0 := by
  rfl

@[simp]
lemma symm_zeroFin (β : CosetEnum R Λ p) : β.equiv.symm β.zeroFin = 0 := by
  rw [Equiv.symm_apply_eq]
  exact β.map_zero.symm

/-- Map a string in `Σ_p^*` (`List (Fin p)`) to a string in `Σ_Λ^*` (`List (R ⧸ Λ)`). -/
def liftList (β : CosetEnum R Λ p) (js : List (Fin p)) : List (R ⧸ Λ) :=
  js.map β.equiv.symm

@[simp]
lemma liftList_nil (β : CosetEnum R Λ p) : β.liftList [] = [] := by
  rfl

@[simp]
lemma liftList_cons (β : CosetEnum R Λ p) (d : Fin p) (ds : List (Fin p)) :
    β.liftList (d :: ds) = β.equiv.symm d :: β.liftList ds := by
  rfl

@[simp]
lemma liftList_append (β : CosetEnum R Λ p) (i j : List (Fin p)) :
    β.liftList (i ++ j) = β.liftList i ++ β.liftList j :=
  List.map_append

end CosetEnum

/-! ### Hydra Map Operations and String Formalism -/

namespace HydraMap

section General

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R}

/-- Evaluation of a `Λ`-Hydra map as a function `H : R → R`, applying the branch corresponding to
the coset `[z]_Λ`. -/
noncomputable def eval (H : HydraMap F R K Λ) (z : R) : R :=
  (H.maps_coset (Ideal.Quotient.mk Λ z) z rfl).choose

@[simp]
lemma algebraMap_eval (H : HydraMap F R K Λ) (z : R) :
    algebraMap R K (H.eval z) =
      H.branch (Ideal.Quotient.mk Λ z) (algebraMap R K z) :=
  (H.maps_coset (Ideal.Quotient.mk Λ z) z rfl).choose_spec

lemma eval_eq_iff (H : HydraMap F R K Λ) (z w : R) :
    H.eval z = w ↔
      H.branch (Ideal.Quotient.mk Λ z) (algebraMap R K z) = algebraMap R K w := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  constructor
  · intro h
    rw [← h, algebraMap_eval]
  · intro h
    exact hinj (by rw [algebraMap_eval, h])

/-- A `Λ`-Hydra map `H` is *integral* if for all `z ∈ R` and all `j ∈ R ⧸ Λ`,
`H_j(z) ∈ R` if and only if `z ∈ j + Λ`. -/
def IsIntegral (H : HydraMap F R K Λ) : Prop :=
  ∀ (z : R) (j : R ⧸ Λ),
    (∃ w : R, algebraMap R K w = H.branch j (algebraMap R K z)) ↔
      Ideal.Quotient.mk Λ z = j

lemma isIntegral_def (H : HydraMap F R K Λ) :
    H.IsIntegral = ∀ (z : R) (j : R ⧸ Λ),
      (∃ w : R, algebraMap R K w = H.branch j (algebraMap R K z)) ↔
        Ideal.Quotient.mk Λ z = j := by
  rfl

/-- The linear endomorphism `1 - r_0 ∈ End_F(K)` associated to the zero coset branch. -/
def oneSubZeroLinear (H : HydraMap F R K Λ) : K →ₗ[F] K :=
  LinearMap.id - (H.branch 0).linear.toLinearMap

@[simp]
lemma oneSubZeroLinear_apply (H : HydraMap F R K Λ) (z : K) :
    H.oneSubZeroLinear z = z - (H.branch 0).linear z := by
  rfl

/-- A `Λ`-Hydra map `H` is *proper* if `1 - r_0 ∈ End_F(K)` is invertible (bijective). -/
def IsProper (H : HydraMap F R K Λ) : Prop :=
  Function.Bijective H.oneSubZeroLinear

lemma isProper_def (H : HydraMap F R K Λ) :
    H.IsProper = Function.Bijective H.oneSubZeroLinear := by
  rfl

/-- A `Λ`-Hydra map `H` is *centered* if `H_0(0) = 0` (equivalently `c_0 = 0`). -/
def IsCentered (H : HydraMap F R K Λ) : Prop :=
  H.branch 0 0 = 0

lemma isCentered_def (H : HydraMap F R K Λ) : H.IsCentered = (H.branch 0 0 = 0) := by
  rfl

@[simp]
lemma isCentered_iff_shift_eq_zero (H : HydraMap F R K Λ) :
    H.IsCentered ↔ (H.branch 0).shift = 0 := by
  simp [IsCentered]

lemma eval_zero_of_isCentered {H : HydraMap F R K Λ} (hH : H.IsCentered) :
    H.eval 0 = 0 := by
  rw [eval_eq_iff]
  simpa using hH

/-- Predicate asserting that every branch of `H` is `K`-linear (scalar multiplication + shift). -/
def IsScalarHydra (H : HydraMap F R K Λ) : Prop :=
  ∀ j : R ⧸ Λ, (H.branch j).IsScalar

/-- Composition sequence `H_j = H_{j_1} ∘ ⋯ ∘ H_{j_N} ∈ Aff_F(K)` for a finite string
`j ∈ Σ_Λ^*` (`List (R ⧸ Λ)`). -/
def compSeq (H : HydraMap F R K Λ) : List (R ⧸ Λ) → AffMap F K
  | [] => 1
  | j :: js => H.branch j * compSeq H js

@[simp]
lemma compSeq_nil (H : HydraMap F R K Λ) : H.compSeq [] = 1 := by
  rfl

@[simp]
lemma compSeq_cons (H : HydraMap F R K Λ) (j : R ⧸ Λ) (js : List (R ⧸ Λ)) :
    H.compSeq (j :: js) = H.branch j * H.compSeq js := by
  rfl

@[simp]
lemma compSeq_append (H : HydraMap F R K Λ) (i j : List (R ⧸ Λ)) :
    H.compSeq (i ++ j) = H.compSeq i * H.compSeq j := by
  induction i with
  | nil => simp
  | cons a as ih => simp [ih, mul_assoc]

/-- The linear multiplier `M_H(j) ∈ End_F^×(K)` of the composition sequence `H_j`. -/
def multSeq (H : HydraMap F R K Λ) (j : List (R ⧸ Λ)) : K ≃ₗ[F] K :=
  (H.compSeq j).linear

/-- The string numen `X_H(j) = H_j(0) ∈ K`. -/
def numenList (H : HydraMap F R K Λ) (j : List (R ⧸ Λ)) : K :=
  (H.compSeq j) 0

lemma numenList_eq_shift (H : HydraMap F R K Λ) (j : List (R ⧸ Λ)) :
    H.numenList j = (H.compSeq j).shift := by
  simp [numenList]

@[simp]
lemma compSeq_apply (H : HydraMap F R K Λ) (j : List (R ⧸ Λ)) (z : K) :
    H.compSeq j z = H.multSeq j z + H.numenList j := by
  simp [multSeq, numenList, AffMap.eval]

@[simp]
lemma multSeq_nil (H : HydraMap F R K Λ) : H.multSeq [] = LinearEquiv.refl F K := by
  rfl

@[simp]
lemma numenList_nil (H : HydraMap F R K Λ) : H.numenList [] = 0 := by
  simp [numenList]

@[simp]
lemma numenList_cons (H : HydraMap F R K Λ) (a : R ⧸ Λ) (js : List (R ⧸ Λ)) :
    H.numenList (a :: js) = H.branch a (H.numenList js) := by
  rw [numenList, compSeq_cons, AffMap.mul_apply, numenList]

/-- Concatenation identity for `M_H`: `M_H(i ∧ j) = M_H(i) ∘ M_H(j)` (Section 6). -/
theorem multSeq_append (H : HydraMap F R K Λ) (i j : List (R ⧸ Λ)) :
    H.multSeq (i ++ j) = (H.multSeq j).trans (H.multSeq i) := by
  simp [multSeq]

/-- Concatenation identity for `X_H`: `X_H(i ∧ j) = H_i(X_H(j))` (Section 6). -/
theorem numenList_append (H : HydraMap F R K Λ) (i j : List (R ⧸ Λ)) :
    H.numenList (i ++ j) = H.compSeq i (H.numenList j) := by
  rw [numenList, compSeq_append, AffMap.mul_apply, numenList]

/-- The `j`-th branch indexed by `j : Fin p` via a coset enumeration `β`. -/
def branchFin (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) (j : Fin p) :
    AffMap F K :=
  H.branch (β.equiv.symm j)

@[simp]
lemma branchFin_zeroFin (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) :
    H.branchFin β β.zeroFin = H.branch 0 := by
  simp [branchFin]

/-- The string numen evaluated on `Σ_p^*` via `β`. -/
def numenFinList (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p)
    (js : List (Fin p)) : K :=
  H.numenList (β.liftList js)

@[simp]
lemma numenFinList_nil (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) :
    H.numenFinList β [] = 0 := by
  simp [numenFinList]

@[simp]
lemma numenFinList_cons (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p)
    (d : Fin p) (ds : List (Fin p)) :
    H.numenFinList β (d :: ds) = H.branchFin β d (H.numenFinList β ds) := by
  rw [numenFinList, CosetEnum.liftList_cons, numenList_cons]
  rfl

private lemma numenFinList_eq_of_digSum_eq_zero {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hC : H.IsCentered) :
    ∀ (js : List (Fin p)), digSum js = 0 → H.numenFinList β js = 0
  | [], _ => by simp
  | d :: ds, h => by
    have hp : 0 < p := β.zero_pos
    rw [digSum_cons] at h
    have hd0 : d.val = 0 := by omega
    have hds0 : digSum ds = 0 := by
      have : p * digSum ds = 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left (Nat.ne_of_gt hp)
    have hd : d = β.zeroFin := Fin.ext hd0
    rw [numenFinList_cons, hd, branchFin_zeroFin, numenFinList_eq_of_digSum_eq_zero β hC ds hds0]
    exact hC

/-- Proposition (Section 6, centered well-definedness): if `H` is centered, then `X_H(i) = X_H(j)`
whenever `DigSum_p(i) = DigSum_p(j)`. -/
theorem numenFinList_eq_of_digSum_eq {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hC : H.IsCentered) :
    ∀ (i j : List (Fin p)), digSum i = digSum j →
      H.numenFinList β i = H.numenFinList β j
  | [], j, h => by
    simp only [digSum_nil] at h
    rw [numenFinList_nil, numenFinList_eq_of_digSum_eq_zero β hC j h.symm]
  | i, [], h => by
    simp only [digSum_nil] at h
    rw [numenFinList_nil, numenFinList_eq_of_digSum_eq_zero β hC i h]
  | a :: as, b :: bs, h => by
    have hp : 0 < p := β.zero_pos
    rw [digSum_cons, digSum_cons] at h
    have hab : a.val = b.val := by
      have h1 := congr_arg (· % p) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h1
      exact h1
    have htail : digSum as = digSum bs := by
      have h2 : p * digSum as = p * digSum bs := by omega
      exact Nat.eq_of_mul_eq_mul_left hp h2
    have ha : a = b := Fin.ext hab
    rw [numenFinList_cons, numenFinList_cons, ha,
      numenFinList_eq_of_digSum_eq β hC as bs htail]

/-- The numen `X_H : ℕ → K` descended to `ℕ` via `ofNatDigits` (matching the quotient map
`Σ_p^* / ~ → K` when `H` is centered). -/
def numenNat (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) (n : ℕ) : K :=
  H.numenFinList β (ofNatDigits β.two_le n)

@[simp]
lemma numenNat_zero (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) :
    H.numenNat β 0 = 0 := by
  simp [numenNat]

lemma numenNat_digSum {H : HydraMap F R K Λ} {p : ℕ} (β : CosetEnum R Λ p)
    (hC : H.IsCentered) (js : List (Fin p)) :
    H.numenNat β (digSum js) = H.numenFinList β js := by
  unfold numenNat
  exact numenFinList_eq_of_digSum_eq β hC _ _ (digSum_ofNatDigits β.two_le _)

lemma numenNat_mul_add {H : HydraMap F R K Λ} {p : ℕ} (β : CosetEnum R Λ p)
    (hC : H.IsCentered) (n : ℕ) (j : Fin p) :
    H.numenNat β (p * n + j.val) = H.branchFin β j (H.numenNat β n) := by
  have h1 : p * n + j.val = digSum (j :: ofNatDigits β.two_le n) := by
    rw [digSum_cons, digSum_ofNatDigits]
    omega
  rw [h1, numenNat_digSum β hC, numenFinList_cons]
  rfl

/-! ### Functional Equation Characterization on `ℕ` (`prop:functional equations`) -/

/-- The set of functions `X : ℕ → K` satisfying `X(p * n + j) = r_j(X(n)) + c_j` for all
`n ∈ ℕ` and `j ∈ Fin p`. -/
def FunctionalEqSolutions (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) :
    Set (ℕ → K) :=
  {X : ℕ → K | ∀ (n : ℕ) (j : Fin p), X (p * n + j.val) = H.branchFin β j (X n)}

/-- The set of fixed points `{z ∈ K | (1 - r_0)(z) = c_0}` governing initial values `X(0)`. -/
def InitialValueSet (H : HydraMap F R K Λ) : Set K :=
  {z : K | H.oneSubZeroLinear z = (H.branch 0).shift}

lemma mem_initialValueSet_iff (H : HydraMap F R K Λ) (z : K) :
    z ∈ H.InitialValueSet ↔ H.branch 0 z = z := by
  simp only [InitialValueSet, Set.mem_ofPred_eq, oneSubZeroLinear_apply]
  change z - (H.branch 0).linear z = (H.branch 0).shift ↔
    (H.branch 0).linear z + (H.branch 0).shift = z
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    have h' : (H.branch 0).linear z + (H.branch 0).shift - (H.branch 0).linear z =
        z - (H.branch 0).linear z := congr_arg (· - (H.branch 0).linear z) h
    have h'' : (H.branch 0).linear z + (H.branch 0).shift - (H.branch 0).linear z =
        (H.branch 0).shift := by ring
    exact h'.symm.trans h''

/-- Construct the solution `X : ℕ → K` of the functional equation from an initial value `z₀`. -/
def mkFunctionalEqSol (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) (z₀ : K) :
    ℕ → K
  | 0 => z₀
  | n + 1 =>
    have hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by have := β.two_le; omega)
    H.branchFin β ⟨(n + 1) % p, Nat.mod_lt _ β.zero_pos⟩ (mkFunctionalEqSol H β z₀ ((n + 1) / p))
termination_by n => n

@[simp]
lemma mkFunctionalEqSol_zero (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) (z₀ : K) :
    H.mkFunctionalEqSol β z₀ 0 = z₀ := by
  rw [mkFunctionalEqSol]

lemma mkFunctionalEqSol_pos (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) (z₀ : K)
    {n : ℕ} (hn : 0 < n) :
    H.mkFunctionalEqSol β z₀ n =
      H.branchFin β ⟨n % p, Nat.mod_lt _ β.zero_pos⟩ (H.mkFunctionalEqSol β z₀ (n / p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [mkFunctionalEqSol]

lemma mkFunctionalEqSol_mem (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p)
    {z₀ : K} (hz₀ : z₀ ∈ H.InitialValueSet) :
    H.mkFunctionalEqSol β z₀ ∈ H.FunctionalEqSolutions β := by
  intro n j
  by_cases h0 : p * n + j.val = 0
  · have hn0 : n = 0 := by
      have hp := β.zero_pos
      nlinarith
    have hj0 : j.val = 0 := by omega
    have hj : j = β.zeroFin := Fin.ext hj0
    rw [hn0, hj, CosetEnum.zeroFin_val, mul_zero, add_zero, mkFunctionalEqSol_zero,
      branchFin_zeroFin]
    exact ((mem_initialValueSet_iff H z₀).mp hz₀).symm
  · have hpos : 0 < p * n + j.val := Nat.pos_of_ne_zero h0
    rw [mkFunctionalEqSol_pos H β z₀ hpos]
    have hmod : (p * n + j.val) % p = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hdiv : (p * n + j.val) / p = n := by
      rw [Nat.mul_add_div β.zero_pos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hfin : (⟨(p * n + j.val) % p, Nat.mod_lt _ β.zero_pos⟩ : Fin p) = j := Fin.ext hmod
    rw [hfin, hdiv]

lemma functionalEqSol_eq_of_zero_eq {H : HydraMap F R K Λ} {p : ℕ} (β : CosetEnum R Λ p)
    {X Y : ℕ → K} (hX : X ∈ H.FunctionalEqSolutions β) (hY : Y ∈ H.FunctionalEqSolutions β)
    (h0 : X 0 = Y 0) : X = Y := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · have hdiv : n / p < n := Nat.div_lt_self hn (by have := β.two_le; omega)
      have hdecomp : p * (n / p) + n % p = n := Nat.div_add_mod n p
      let j : Fin p := ⟨n % p, Nat.mod_lt _ β.zero_pos⟩
      have hXn := hX (n / p) j
      have hYn := hY (n / p) j
      change X (p * (n / p) + n % p) = H.branchFin β j (X (n / p)) at hXn
      change Y (p * (n / p) + n % p) = H.branchFin β j (Y (n / p)) at hYn
      rw [hdecomp] at hXn hYn
      rw [hXn, hYn, ih (n / p) hdiv]

/-- Proposition (`prop:functional equations`): the set of functions `X : ℕ → K` satisfying
`X(p * n + j) = r_j(X(n)) + c_j` for all `n ∈ ℕ, j ∈ Fin p` is in bijective correspondence with
`{z ∈ K | (1 - r_0)(z) = c_0}` via evaluation at `0`. -/
def numenFunctionalEqEquiv (H : HydraMap F R K Λ) {p : ℕ} (β : CosetEnum R Λ p) :
    H.FunctionalEqSolutions β ≃ H.InitialValueSet where
  toFun X := ⟨X.1 0, by
    rw [mem_initialValueSet_iff]
    have h := X.2 0 β.zeroFin
    rw [CosetEnum.zeroFin_val, mul_zero, add_zero, branchFin_zeroFin] at h
    exact h.symm⟩
  invFun z := ⟨H.mkFunctionalEqSol β z.1, H.mkFunctionalEqSol_mem β z.2⟩
  left_inv X := by
    apply Subtype.ext
    have h0mem : X.1 0 ∈ H.InitialValueSet := by
      rw [mem_initialValueSet_iff]
      have h := X.2 0 β.zeroFin
      rw [CosetEnum.zeroFin_val, mul_zero, add_zero, branchFin_zeroFin] at h
      exact h.symm
    exact functionalEqSol_eq_of_zero_eq β (H.mkFunctionalEqSol_mem β h0mem) X.2 (by simp)
  right_inv z := by
    apply Subtype.ext
    simp

/-- Part I of `prop:functional equations`: if `H` is proper, there is a unique solution
`X : ℕ → K` to `X(pn + j) = r_j(X(n)) + c_j`, and its value at `0` satisfies
`(1 - r_0)(X(0)) = c_0`. -/
theorem existsUnique_functionalEqSolution_of_isProper {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) :
    ∃! X : ℕ → K, X ∈ H.FunctionalEqSolutions β := by
  obtain ⟨z₀, hz₀⟩ := hP.2 (H.branch 0).shift
  refine ⟨H.mkFunctionalEqSol β z₀, H.mkFunctionalEqSol_mem β hz₀, fun Y hY ↦ ?_⟩
  have hY0 : H.oneSubZeroLinear (Y 0) = (H.branch 0).shift :=
    (H.numenFunctionalEqEquiv β ⟨Y, hY⟩).2
  have heq0 : Y 0 = z₀ := hP.1 (hY0.trans hz₀.symm)
  exact functionalEqSol_eq_of_zero_eq β hY (H.mkFunctionalEqSol_mem β hz₀)
    (by rw [mkFunctionalEqSol_zero]; exact heq0)

/-- Part II of `prop:functional equations`: the functional equation admits a solution if and only
if there exists `z ∈ K` with `(1 - r_0)(z) = c_0`. -/
theorem nonempty_functionalEqSolutions_iff (H : HydraMap F R K Λ) {p : ℕ}
    (β : CosetEnum R Λ p) :
    (H.FunctionalEqSolutions β).Nonempty ↔ H.InitialValueSet.Nonempty := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨(H.numenFunctionalEqEquiv β ⟨X, hX⟩).1, (H.numenFunctionalEqEquiv β ⟨X, hX⟩).2⟩
  · rintro ⟨z, hz⟩
    exact ⟨H.mkFunctionalEqSol β z, H.mkFunctionalEqSol_mem β hz⟩

/-- For a proper Hydra map `H`, the unique solution `X_H : ℕ → K` to the functional equations
`X_H(pn + j) = r_j(X_H(n)) + c_j`. -/
noncomputable def properNumenNat {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) : ℕ → K :=
  (existsUnique_functionalEqSolution_of_isProper β hP).choose

lemma properNumenNat_mem {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) :
    properNumenNat β hP ∈ H.FunctionalEqSolutions β :=
  (existsUnique_functionalEqSolution_of_isProper β hP).choose_spec.1

lemma properNumenNat_mul_add {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (n : ℕ) (j : Fin p) :
    properNumenNat β hP (p * n + j.val) = H.branchFin β j (properNumenNat β hP n) :=
  properNumenNat_mem β hP n j

lemma properNumenNat_unique {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) {X : ℕ → K}
    (hX : X ∈ H.FunctionalEqSolutions β) : X = properNumenNat β hP :=
  (existsUnique_functionalEqSolution_of_isProper β hP).choose_spec.2 X hX

lemma properNumenNat_eq_numenNat {H : HydraMap F R K Λ} {p : ℕ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) :
    properNumenNat β hP = H.numenNat β := by
  symm
  exact properNumenNat_unique β hP fun n j ↦ H.numenNat_mul_add β hC n j

end General

/-! ### Concrete Intended-Domain Examples: Collatz and Shortened Collatz Maps -/

section CollatzExamples

/-- The ideal `2ℤ ⊂ ℤ`. -/
def twoIdeal : Ideal ℤ :=
  Ideal.span {(2 : ℤ)}

lemma twoIdeal_ne_bot : twoIdeal ≠ ⊥ := by
  intro h
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  simp at h2

lemma twoIdeal_ne_top : twoIdeal ≠ ⊤ := by
  intro h
  have h1 : (1 : ℤ) ∈ twoIdeal := h ▸ Submodule.mem_top
  rw [twoIdeal, Ideal.mem_span_singleton] at h1
  omega

/-- The quotient `ℤ ⧸ 2ℤ` has exactly two elements: `0` and `1`. -/
lemma quotTwo_eq_zero_or_one (j : ℤ ⧸ twoIdeal) : j = 0 ∨ j = 1 := by
  induction j using Quotient.inductionOn' with
  | h z =>
    change Ideal.Quotient.mk twoIdeal z = 0 ∨ Ideal.Quotient.mk twoIdeal z = 1
    rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton]
      exact ⟨k, by omega⟩
    · right
      have hsub : z - 1 ∈ twoIdeal := by
        rw [twoIdeal, Ideal.mem_span_singleton]
        exact ⟨k, by omega⟩
      have h1 : Ideal.Quotient.mk twoIdeal (z - 1) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
      simpa [sub_eq_zero] using h1

lemma quotTwo_one_ne_zero : (1 : ℤ ⧸ twoIdeal) ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) ∈ twoIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp h
  rw [twoIdeal, Ideal.mem_span_singleton] at h1
  omega

/-- Canonical coset enumeration `(ℤ ⧸ 2ℤ) ≃ Fin 2` mapping `0 ↦ 0` and `1 ↦ 1`. -/
noncomputable def twoCosetEnum : CosetEnum ℤ twoIdeal 2 where
  two_le := le_rfl
  equiv :=
    { toFun := fun j ↦ by
        classical
        exact if j = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then 0 else 1
      left_inv := fun j ↦ by
        classical
        rcases quotTwo_eq_zero_or_one j with rfl | rfl <;> simp [quotTwo_one_ne_zero]
      right_inv := fun i ↦ by
        classical
        fin_cases i <;> simp [quotTwo_one_ne_zero] }
  map_zero := by
    classical
    simp

@[simp]
lemma twoCosetEnum_symm_zero : twoCosetEnum.equiv.symm 0 = 0 := by
  simp [twoCosetEnum]

@[simp]
lemma twoCosetEnum_symm_one : twoCosetEnum.equiv.symm 1 = 1 := by
  simp [twoCosetEnum]

/-- The shortened Collatz map `T_3 : ℤ → ℤ`, sending even `n` to `n/2` and odd `n` to `(3n+1)/2`,
realized as a `2ℤ`-Hydra map on `ℚ`. -/
noncomputable def shortenedCollatz : HydraMap ℚ ℤ ℚ twoIdeal where
  ideal_ne_bot := twoIdeal_ne_bot
  ideal_ne_top := twoIdeal_ne_top
  branch j := by
    classical
    exact if j = 0 then
      AffMap.ofScalar (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
    else
      AffMap.ofScalar (Units.mk0 (3 / 2 : ℚ) (by norm_num)) (1 / 2)
  maps_coset j z hz := by
    classical
    rcases quotTwo_eq_zero_or_one j with rfl | rfl
    · have hmem : z ∈ twoIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hz
      rw [twoIdeal, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      simp only [↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, eq_intCast]
      push_cast
      ring
    · have hsub : z - 1 ∈ twoIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz, map_one, sub_self]
      rw [twoIdeal, Ideal.mem_span_singleton] at hsub
      rcases hsub with ⟨k, hk⟩
      have hz' : z = 2 * k + 1 := by omega
      refine ⟨3 * k + 2, ?_⟩
      simp only [quotTwo_one_ne_zero, ↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, eq_intCast]
      rw [hz']
      push_cast
      ring

lemma shortenedCollatz_branch_zero (z : ℚ) :
    shortenedCollatz.branch 0 z = (1 / 2 : ℚ) * z := by
  classical
  change (if (0 : ℤ ⧸ twoIdeal) = 0 then
      AffMap.ofScalar (F := ℚ) (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
    else
      AffMap.ofScalar (F := ℚ) (Units.mk0 (3 / 2 : ℚ) (by norm_num)) (1 / 2)) z = (1 / 2 : ℚ) * z
  simp

lemma shortenedCollatz_branch_one (z : ℚ) :
    shortenedCollatz.branch 1 z = (3 / 2 : ℚ) * z + 1 / 2 := by
  classical
  change (if (1 : ℤ ⧸ twoIdeal) = 0 then
      AffMap.ofScalar (F := ℚ) (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
    else
      AffMap.ofScalar (F := ℚ) (Units.mk0 (3 / 2 : ℚ) (by norm_num)) (1 / 2)) z =
    (3 / 2 : ℚ) * z + 1 / 2
  simp [quotTwo_one_ne_zero]

lemma shortenedCollatz_isCentered : shortenedCollatz.IsCentered := by
  rw [IsCentered, shortenedCollatz_branch_zero]
  ring

lemma shortenedCollatz_isProper : shortenedCollatz.IsProper := by
  rw [IsProper]
  constructor
  · intro x y hxy
    simp only [oneSubZeroLinear_apply, shortenedCollatz, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0] at hxy
    linarith
  · intro y
    refine ⟨2 * y, ?_⟩
    simp only [oneSubZeroLinear_apply, shortenedCollatz, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0]
    ring

lemma shortenedCollatz_isIntegral : shortenedCollatz.IsIntegral := by
  intro z j
  constructor
  · rintro ⟨w, hw⟩
    rcases quotTwo_eq_zero_or_one j with rfl | rfl
    · rw [shortenedCollatz_branch_zero] at hw
      have h2 : (2 : ℤ) * w = z := by
        have hq : ((2 * w : ℤ) : ℚ) = (z : ℚ) := by
          push_cast
          have hw' : (w : ℚ) = (1 / 2 : ℚ) * (z : ℚ) := by simpa using hw
          linarith
        exact_mod_cast hq
      rw [Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton]
      exact ⟨w, h2.symm⟩
    · rw [shortenedCollatz_branch_one] at hw
      have h2 : (2 : ℤ) * w = 3 * z + 1 := by
        have hq : ((2 * w : ℤ) : ℚ) = ((3 * z + 1 : ℤ) : ℚ) := by
          push_cast
          have hw' : (w : ℚ) = (3 / 2 : ℚ) * (z : ℚ) + 1 / 2 := by simpa using hw
          linarith
        exact_mod_cast hq
      have hsub : z - 1 ∈ twoIdeal := by
        rw [twoIdeal, Ideal.mem_span_singleton]
        exact ⟨w - z - 1, by omega⟩
      have h0 : Ideal.Quotient.mk twoIdeal (z - 1) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
      simpa [sub_eq_zero] using h0
  · intro hj
    exact shortenedCollatz.maps_coset j z hj

lemma shortenedCollatz_isScalar : shortenedCollatz.IsScalarHydra := by
  intro j
  rcases quotTwo_eq_zero_or_one j with rfl | rfl
  · exact ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), fun z ↦ by simp [shortenedCollatz]⟩
  · exact ⟨Units.mk0 (3 / 2 : ℚ) (by norm_num), fun z ↦ by
      simp [shortenedCollatz, quotTwo_one_ne_zero]⟩

lemma shortenedCollatz_eval_even (k : ℤ) : shortenedCollatz.eval (2 * k) = k := by
  rw [eval_eq_iff]
  have h0 : Ideal.Quotient.mk twoIdeal (2 * k) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton]
    exact ⟨k, rfl⟩
  rw [h0, shortenedCollatz_branch_zero]
  simp only [eq_intCast]
  push_cast
  ring

lemma shortenedCollatz_eval_odd (k : ℤ) : shortenedCollatz.eval (2 * k + 1) = 3 * k + 2 := by
  rw [eval_eq_iff]
  have h1 : Ideal.Quotient.mk twoIdeal (2 * k + 1) = 1 := by
    have hsub : (2 * k + 1) - 1 ∈ twoIdeal := by
      rw [twoIdeal, Ideal.mem_span_singleton]
      exact ⟨k, by omega⟩
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
    simpa [sub_eq_zero] using h0
  rw [h1, shortenedCollatz_branch_one]
  simp only [eq_intCast]
  push_cast
  ring

/-- Concrete witness for the Section 5 (`Hydra_Map_Formalism.tex:844`) domain clarification:
`shortenedCollatz` is proper, centered, integral, and scalar, yet its even branch `z ↦ z / 2`
does not map every integer into `ℤ` (at `z = 1 ∉ 0 + 2ℤ`, `1 / 2 ∉ ℤ`). -/
theorem shortenedCollatz_branch_zero_not_all_int :
    shortenedCollatz.IsProper ∧ shortenedCollatz.IsCentered ∧
      shortenedCollatz.IsIntegral ∧ shortenedCollatz.IsScalarHydra ∧
      ¬ ∃ w : ℤ, algebraMap ℤ ℚ w = shortenedCollatz.branch 0 (algebraMap ℤ ℚ 1) := by
  refine ⟨shortenedCollatz_isProper, shortenedCollatz_isCentered,
    shortenedCollatz_isIntegral, shortenedCollatz_isScalar, ?_⟩
  rintro ⟨w, hw⟩
  rw [shortenedCollatz_branch_zero, map_one] at hw
  have h2 : (2 : ℤ) * w = 1 := by
    have hq : ((2 * w : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      have hw' : (w : ℚ) = 1 / 2 := by simpa using hw
      linarith
    exact_mod_cast hq
  omega

/-- The classic Collatz map `C : ℤ → ℤ`, sending even `n` to `n/2` and odd `n` to `3n + 1`,
as a `2ℤ`-Hydra map on `ℚ`. -/
noncomputable def classicCollatz : HydraMap ℚ ℤ ℚ twoIdeal where
  ideal_ne_bot := twoIdeal_ne_bot
  ideal_ne_top := twoIdeal_ne_top
  branch j := by
    classical
    exact if j = 0 then
      AffMap.ofScalar (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
    else
      AffMap.ofScalar (Units.mk0 (3 : ℚ) (by norm_num)) 1
  maps_coset j z hz := by
    classical
    rcases quotTwo_eq_zero_or_one j with rfl | rfl
    · have hmem : z ∈ twoIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hz
      rw [twoIdeal, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      simp only [↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, eq_intCast]
      push_cast
      ring
    · refine ⟨3 * z + 1, ?_⟩
      simp only [quotTwo_one_ne_zero, ↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, eq_intCast]
      push_cast
      ring

lemma classicCollatz_branch_one (z : ℚ) :
    classicCollatz.branch 1 z = 3 * z + 1 := by
  classical
  change (if (1 : ℤ ⧸ twoIdeal) = 0 then
      AffMap.ofScalar (F := ℚ) (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
    else
      AffMap.ofScalar (F := ℚ) (Units.mk0 (3 : ℚ) (by norm_num)) 1) z = 3 * z + 1
  simp [quotTwo_one_ne_zero]

/-- The classic Collatz map is not integral, since its odd branch `3z + 1` maps even integers into
`ℤ` as well. -/
lemma classicCollatz_not_isIntegral : ¬ classicCollatz.IsIntegral := by
  intro hInt
  have hmem : ∃ w : ℤ, algebraMap ℤ ℚ w = classicCollatz.branch 1 (algebraMap ℤ ℚ 0) := by
    refine ⟨1, ?_⟩
    rw [map_zero, classicCollatz_branch_one]
    norm_num
  have h01 : Ideal.Quotient.mk twoIdeal (0 : ℤ) = (1 : ℤ ⧸ twoIdeal) :=
    (hInt 0 1).mp hmem
  rw [map_zero] at h01
  exact quotTwo_one_ne_zero h01.symm

end CollatzExamples

end HydraMap

end Papers.arxiv_2601_17030
