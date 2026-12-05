module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Polynomial Approximations and Degree Lower Bounds for `AND`

This module formalizes the torus polynomial definitions, symmetry notions, integer base-`p`
modular encodings, open conjectures, and degree lower bounds for `AND` from Sections 1, 2, 4, 5,
and the Discussion of Krishan and Sarma (`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.boolPoint`: embedding of `{0, 1}^n` (`Cslib.BitString n`) into
  `Fin n → R`.
* `Papers.arxiv_2607_10236.andFun`: the `n`-bit conjunction `AND_n`, transparently recalling
  `Cslib.threshold n n`.
* `Papers.arxiv_2607_10236.modZeroFun`, `Papers.arxiv_2607_10236.modSetFun`: the zero-accepting
  modular gate `MOD_m` (`main.tex:173-177`) and residue-set modular function `MOD_m^A`
  (`main.tex:605-611`).
* `Papers.arxiv_2607_10236.IsTorusApprox`, `Papers.arxiv_2607_10236.IsAlphaTorusApprox`:
  `ε`-torus polynomial approximations (Definition 2.2) and `α`-torus polynomial approximations
  (Definition 4.1).
* `Papers.arxiv_2607_10236.symTorusDegree`: the minimum total degree `μ(f)` of a symmetric torus
  polynomial approximating `f` within `1 / (20 * n)` (`main.tex:100`).
* `Papers.arxiv_2607_10236.IsGroupSymmetricPoly`: `Γ`-symmetric multivariate polynomials for
  `Γ ≤ S_n` (Definition 2.3).
* `Papers.arxiv_2607_10236.IsIntBaseApprox`: integer base-`p` modular polynomial encodings at
  scale `p ^ ℓ` and precision `e` (`main.tex:348-350, 373-375, 530-532`).
* `Papers.arxiv_2607_10236.TorusAndSuperlogConjecture`,
  `Papers.arxiv_2607_10236.AlphaTorusAndSuperlogConjecture`: Conjectures 1.1 and 4.1.

## Main results

* `Papers.arxiv_2607_10236.sym_torus_approx_and_degree_lb`,
  `Papers.arxiv_2607_10236.symTorusDegree_and_lb`: Theorem 2.1,
  `n < (deg(P) + 1)^2 * (⌊log₂(n + 1)⌋ + 1)` for every symmetric torus polynomial approximating
  `AND_n` within `1 / (20 * n)` (and more generally `< 1 / (2 * n)`).
* `Papers.arxiv_2607_10236.torus_approx_and_degree_gt_log_inv_eps_sub_one`: Discussion Theorem
  (`main.tex:633-671`), `deg(P) > log₂(1 / ε) - 1` for torus polynomials approximating `AND_n`
  within `< ε` whenever `2 * (log₂(1 / ε))^2 ≤ (1 - 4 * ε) * n`.
* `Papers.arxiv_2607_10236.exists_torus_approx_and_deg_le_log_inv_eps_sub_one`: boundary witness
  showing `P(x) = (1 / 2) ∏_i x_i` has degree `n < log₂(1 / ε) - 1` when `ε < 2^{-(n + 1)}`.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
* Abhishek Bhrushundi, Kaave Hosseini, Shachar Lovett, and Sankeerth Rao, *Torus polynomials: an
  algebraic approach to ACC lower bounds*, ITCS 2019.
* Vaibhav Krishan and Sundar Vishwanathan, *Lower Bounds on Approximating Boolean Functions by
  Torus Polynomials*, ITCS 2026.
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Boolean cube embeddings, `AND_n`, and zero-accepting `MOD_m` -/

/-- Embedding of a Boolean bit string `a ∈ {0, 1}^n` into `Fin n → R` via `0` and `1`. -/
@[expose] def boolPoint (R : Type*) [CommRing R] {n : ℕ} (a : Cslib.BitString n) : Fin n → R :=
  fun i => Cslib.BitString.bitVal R (a i)

@[simp]
theorem boolPoint_apply (R : Type*) [CommRing R] {n : ℕ} (a : Cslib.BitString n) (i : Fin n) :
    boolPoint R a i = Cslib.BitString.bitVal R (a i) :=
  rfl

theorem boolPoint_comp {R : Type*} [CommRing R] {m n : ℕ} (a : Cslib.BitString n)
    (g : Fin m → Fin n) :
    boolPoint R (a ∘ g) = boolPoint R a ∘ g :=
  rfl

theorem map_boolPoint {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (a : Cslib.BitString n) :
    φ ∘ boolPoint R a = boolPoint S a := by
  funext i
  change φ (Cslib.BitString.bitVal R (a i)) = Cslib.BitString.bitVal S (a i)
  cases a i <;> simp [Cslib.BitString.bitVal]

theorem totalDegree_neg_eq {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    (-P).totalDegree = P.totalDegree := by
  classical
  simp only [MvPolynomial.totalDegree]
  congr 1
  ext d
  simp [MvPolynomial.mem_support_iff]

theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add P (-Q)).trans (by rw [totalDegree_neg_eq])

/-- The `n`-bit `AND` Boolean function, transparently recalling `Cslib.threshold n n`. -/
abbrev andFun (n : ℕ) : Cslib.BooleanFunction n :=
  Cslib.threshold n n

theorem andFun_eq_true_iff {n : ℕ} {a : Cslib.BitString n} :
    andFun n a = true ↔ ∀ i : Fin n, a i = true := by
  rw [andFun, Cslib.threshold_self, decide_eq_true_eq]

theorem andFun_eq_true_iff_weight {n : ℕ} {a : Cslib.BitString n} :
    andFun n a = true ↔ Cslib.BitString.weight a = n := by
  have hle := Cslib.BitString.weight_le_length a
  rw [andFun, Cslib.threshold_eq_true_iff]
  omega

theorem andFun_of_weight_lt {n : ℕ} {a : Cslib.BitString n}
    (ha : Cslib.BitString.weight a < n) :
    andFun n a = false := by
  rw [← Bool.not_eq_true, andFun_eq_true_iff_weight]
  omega

/-- The zero-accepting `MOD_m` Boolean function (`main.tex:173-177`): outputs `true` iff the
Hamming weight of the input is divisible by `m`. -/
@[expose] def modZeroFun (m n : ℕ) (a : Cslib.BitString n) : Bool :=
  decide (Cslib.BitString.weight a % m = 0)

/-- `modZeroFun m n` is the Boolean negation of `Cslib.Circuits.Boolean.modGate m n`. -/
theorem modZeroFun_eq_not_modGate (m n : ℕ) (a : Cslib.BitString n) :
    modZeroFun m n a = !Cslib.Circuits.Boolean.modGate m n a := by
  rw [modZeroFun, Cslib.Circuits.Boolean.modGate, Cslib.BitString.weight, decide_not, Bool.not_not]

theorem isSymmetric_modZeroFun (m n : ℕ) :
    Cslib.BooleanFunction.IsSymmetric (modZeroFun m n) :=
  fun _ _ h => by simp only [modZeroFun, h]

/-- `modZeroFun m n a` evaluates to `true` iff `weight a % m = 0`. -/
theorem modZeroFun_eq_true_iff (m n : ℕ) (a : Cslib.BitString n) :
    modZeroFun m n a = true ↔ Cslib.BitString.weight a % m = 0 := by
  simp [modZeroFun]

/-- `modZeroFun` depends only on the residue `weight a % m`. -/
theorem modZeroFun_congr_mod {m n₁ n₂ : ℕ} {a : Cslib.BitString n₁} {b : Cslib.BitString n₂}
    (h : Cslib.BitString.weight a % m = Cslib.BitString.weight b % m) :
    modZeroFun m n₁ a = modZeroFun m n₂ b := by
  simp only [modZeroFun, h]

/-- The residue-set modular Boolean function `MOD_m^A` (`main.tex:605-611`): outputs `true` iff
`weight a mod m ∈ A`. -/
@[expose] def modSetFun (m : ℕ) (A : Finset ℕ) (n : ℕ) (a : Cslib.BitString n) : Bool :=
  decide (Cslib.BitString.weight a % m ∈ A)

theorem isSymmetric_modSetFun (m : ℕ) (A : Finset ℕ) (n : ℕ) :
    Cslib.BooleanFunction.IsSymmetric (modSetFun m A n) :=
  fun _ _ h => by simp only [modSetFun, h]

/-- `modSetFun m A n a` evaluates to `true` iff `weight a % m ∈ A`. -/
theorem modSetFun_eq_true_iff (m : ℕ) (A : Finset ℕ) (n : ℕ) (a : Cslib.BitString n) :
    modSetFun m A n a = true ↔ Cslib.BitString.weight a % m ∈ A := by
  simp [modSetFun]

/-- `modSetFun` depends only on the residue `weight a % m`. -/
theorem modSetFun_congr_mod {m n₁ n₂ : ℕ} (A : Finset ℕ) {a : Cslib.BitString n₁}
    {b : Cslib.BitString n₂} (h : Cslib.BitString.weight a % m = Cslib.BitString.weight b % m) :
    modSetFun m A n₁ a = modSetFun m A n₂ b := by
  simp only [modSetFun, h]

theorem modSetFun_singleton_zero (m n : ℕ) (a : Cslib.BitString n) :
    modSetFun m {0} n a = modZeroFun m n a := by
  simp only [modSetFun, modZeroFun, mem_singleton]

/-! ### 2. Torus polynomials, `α`-torus polynomials, and `Γ`-symmetry -/

/-- **Definition 2.2 (`main.tex:183-190`)**: `P ∈ ℝ[x₁, ..., xₙ]` is a torus polynomial
approximating `f : {0, 1}^n → {0, 1}` within error `ε` (`0 ≤ ε < 1 / 4`) if there exists an
integer function `Z : {0, 1}^n → ℤ` such that `|P(a) - (Z(a) + f(a) / 2)| ≤ ε` for all
`a ∈ {0, 1}^n`. -/
@[expose] def IsTorusApprox {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : Cslib.BooleanFunction n)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 4 ∧
    ∃ Z : Cslib.BitString n → ℤ, ∀ a : Cslib.BitString n,
      |MvPolynomial.eval (boolPoint ℝ a) P -
        ((Z a : ℝ) + Cslib.BitString.bitVal ℝ (f a) / 2)| ≤ ε

/-- **Definition 4.1 (`main.tex:522-524`)**: for `α ∈ (0, 1)`, `P ∈ ℝ[x₁, ..., xₙ]` is an
`α`-torus polynomial approximating `f : {0, 1}^n → {0, 1}` within error `ε` (`0 ≤ ε`) if there
exists `Z : {0, 1}^n → ℤ` such that `|P(a) - (Z(a) + α * f(a))| ≤ ε` for all `a ∈ {0, 1}^n`. -/
@[expose] def IsAlphaTorusApprox {n : ℕ} (α : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (f : Cslib.BooleanFunction n) (ε : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 ≤ ε ∧
    ∃ Z : Cslib.BitString n → ℤ, ∀ a : Cslib.BitString n,
      |MvPolynomial.eval (boolPoint ℝ a) P -
        ((Z a : ℝ) + α * Cslib.BitString.bitVal ℝ (f a))| ≤ ε

/-- For `ε < 1 / 4`, a standard torus polynomial approximation is equivalently a `(1 / 2)`-torus
polynomial approximation. -/
theorem isTorusApprox_iff_isAlphaTorusApprox_half {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (f : Cslib.BooleanFunction n) {ε : ℝ} (hε : ε < 1 / 4) :
    IsTorusApprox P f ε ↔ IsAlphaTorusApprox (1 / 2) P f ε := by
  refine ⟨fun ⟨h0, _, Z, hZ⟩ => ⟨by norm_num, by norm_num, h0, Z, fun a => ?_⟩,
    fun ⟨_, _, h0, Z, hZ⟩ => ⟨h0, hε, Z, fun a => ?_⟩⟩
  · simpa only [one_div, inv_mul_eq_div] using hZ a
  · simpa only [one_div, inv_mul_eq_div] using hZ a

theorem IsTorusApprox.mono_err {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {f : Cslib.BooleanFunction n} {ε ε' : ℝ} (h : IsTorusApprox P f ε) (hle : ε ≤ ε')
    (hε' : ε' < 1 / 4) :
    IsTorusApprox P f ε' := by
  obtain ⟨h0, _, Z, hZ⟩ := h
  exact ⟨h0.trans hle, hε', Z, fun a => (hZ a).trans hle⟩

theorem IsAlphaTorusApprox.mono_err {n : ℕ} {α : ℝ} {P : MvPolynomial (Fin n) ℝ}
    {f : Cslib.BooleanFunction n} {ε ε' : ℝ} (h : IsAlphaTorusApprox α P f ε) (hle : ε ≤ ε') :
    IsAlphaTorusApprox α P f ε' := by
  obtain ⟨hα0, hα1, h0, Z, hZ⟩ := h
  exact ⟨hα0, hα1, h0.trans hle, Z, fun a => (hZ a).trans hle⟩

/-- **Definition 2.3 (`main.tex:194-200`)**: for a subgroup `Γ ≤ S_n`, a polynomial
`P ∈ R[x₁, ..., xₙ]` is `Γ`-symmetric if `rename π P = P` for every `π ∈ Γ`. -/
@[expose] def IsGroupSymmetricPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ π ∈ Γ, MvPolynomial.rename π P = P

/-- At `Γ = ⊤` (`S_n`), `IsGroupSymmetricPoly` coincides with `MvPolynomial.IsSymmetric`. -/
theorem isGroupSymmetricPoly_top_iff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin n) R) :
    IsGroupSymmetricPoly ⊤ P ↔ P.IsSymmetric :=
  ⟨fun h π => h π (Subgroup.mem_top π), fun h π _ => h π⟩

/-- Orbit-coefficient characterization of `Γ`-symmetry (`main.tex:199`): `P` is `Γ`-symmetric iff
monomials in the same `Γ`-orbit have equal coefficients. -/
theorem isGroupSymmetricPoly_iff_coeff_orbit {n : ℕ} {R : Type*} [CommSemiring R]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (P : MvPolynomial (Fin n) R) :
    IsGroupSymmetricPoly Γ P ↔
      ∀ π ∈ Γ, ∀ d : Fin n →₀ ℕ, P.coeff (d.mapDomain π) = P.coeff d := by
  refine ⟨fun h π hπ d => ?_, fun h π hπ => ?_⟩
  · rw [← h π hπ, MvPolynomial.coeff_rename_mapDomain π π.injective]
    rw [h π hπ]
  · ext d
    have hd : d = (d.mapDomain π.symm).mapDomain π := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain π π.injective]
    exact (h π hπ (d.mapDomain π.symm)).symm

namespace IsGroupSymmetricPoly

section CommSemiring

variable {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
  {Γ : Subgroup (Equiv.Perm (Fin n))} {P Q : MvPolynomial (Fin n) R}

theorem C (r : R) : IsGroupSymmetricPoly Γ (MvPolynomial.C r) :=
  fun π _ => MvPolynomial.rename_C π r

theorem zero : IsGroupSymmetricPoly Γ (0 : MvPolynomial (Fin n) R) :=
  fun _ _ => map_zero _

theorem one : IsGroupSymmetricPoly Γ (1 : MvPolynomial (Fin n) R) :=
  fun _ _ => map_one _

theorem add (hP : IsGroupSymmetricPoly Γ P) (hQ : IsGroupSymmetricPoly Γ Q) :
    IsGroupSymmetricPoly Γ (P + Q) :=
  fun π hπ => by rw [map_add, hP π hπ, hQ π hπ]

theorem mul (hP : IsGroupSymmetricPoly Γ P) (hQ : IsGroupSymmetricPoly Γ Q) :
    IsGroupSymmetricPoly Γ (P * Q) :=
  fun π hπ => by rw [map_mul, hP π hπ, hQ π hπ]

theorem pow (hP : IsGroupSymmetricPoly Γ P) (k : ℕ) :
    IsGroupSymmetricPoly Γ (P ^ k) :=
  fun π hπ => by rw [map_pow, hP π hπ]

theorem smul (r : R) (hP : IsGroupSymmetricPoly Γ P) :
    IsGroupSymmetricPoly Γ (r • P) :=
  fun π hπ => by rw [AlgHom.map_smul_of_tower, hP π hπ]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → MvPolynomial (Fin n) R}
    (hF : ∀ i ∈ s, IsGroupSymmetricPoly Γ (F i)) :
    IsGroupSymmetricPoly Γ (∑ i ∈ s, F i) :=
  fun π hπ => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => hF i hi π hπ

theorem map (hP : IsGroupSymmetricPoly Γ P) (φ : R →+* S) :
    IsGroupSymmetricPoly Γ (P.map φ) :=
  fun π hπ => by rw [← MvPolynomial.map_rename, hP π hπ]

theorem anti {Γ₁ Γ₂ : Subgroup (Equiv.Perm (Fin n))} (hΓ : Γ₁ ≤ Γ₂)
    (hP : IsGroupSymmetricPoly Γ₂ P) :
    IsGroupSymmetricPoly Γ₁ P :=
  fun π hπ => hP π (hΓ hπ)

end CommSemiring

section CommRing

variable {n : ℕ} {R : Type*} [CommRing R]
  {Γ : Subgroup (Equiv.Perm (Fin n))} {P Q : MvPolynomial (Fin n) R}

theorem neg (hP : IsGroupSymmetricPoly Γ P) : IsGroupSymmetricPoly Γ (-P) :=
  fun π hπ => by rw [map_neg, hP π hπ]

theorem sub (hP : IsGroupSymmetricPoly Γ P) (hQ : IsGroupSymmetricPoly Γ Q) :
    IsGroupSymmetricPoly Γ (P - Q) :=
  fun π hπ => by rw [map_sub, hP π hπ, hQ π hπ]

end CommRing

end IsGroupSymmetricPoly

/-! ### 3. Exact symmetric Lagrange-cube indicator and `symTorusDegree` (`μ(f)`) -/

/-- Exact symmetric polynomial indicator of Hamming weight `w` on `{0, 1}^n`:
`∑_{S ∈ powersetCard w univ} (∏_{i ∈ S} X_i) * (∏_{i ∈ univ \ S} (1 - X_i))`. -/
noncomputable def weightLayerPoly (n w : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard w,
    (∏ i ∈ S, MvPolynomial.X i) * (∏ i ∈ univ \ S, (1 - MvPolynomial.X i))

theorem isSymmetric_weightLayerPoly (n w : ℕ) : (weightLayerPoly n w).IsSymmetric := by
  intro π
  unfold weightLayerPoly
  rw [map_sum]
  refine Finset.sum_nbij' (fun S => S.map π.toEmbedding) (fun T => T.map π.symm.toEmbedding)
    (fun S hS => ?_) (fun T hT => ?_) (fun S _ => ?_) (fun T _ => ?_) (fun S _ => ?_)
  · rw [mem_powersetCard] at hS ⊢
    exact ⟨subset_univ _, (card_map _).trans hS.2⟩
  · rw [mem_powersetCard] at hT ⊢
    exact ⟨subset_univ _, (card_map _).trans hT.2⟩
  · ext i
    simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, ⟨k, hk, hkj⟩, hji⟩ => by subst hkj hji; simpa using hk,
      fun hi => ⟨π i, ⟨i, hi, rfl⟩, π.symm_apply_apply i⟩⟩
  · ext i
    simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, ⟨k, hk, hkj⟩, hji⟩ => by subst hkj hji; simpa using hk,
      fun hi => ⟨π.symm i, ⟨i, hi, rfl⟩, π.apply_symm_apply i⟩⟩
  · rw [map_mul, map_prod, map_prod, prod_map,
      prod_congr rfl fun i _ => MvPolynomial.rename_X π i]
    congr 1
    have hsdiff : (univ : Finset (Fin n)) \ S.map π.toEmbedding = (univ \ S).map π.toEmbedding := by
      ext j
      simp only [mem_sdiff, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun hj => ⟨π.symm j, fun hs => hj ⟨π.symm j, hs, π.apply_symm_apply j⟩,
        π.apply_symm_apply j⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩ ⟨i', hi', hπ⟩
      exact hi (π.injective hπ ▸ hi')
    rw [hsdiff, prod_map]
    exact prod_congr rfl fun i _ => by rw [map_sub, map_one, MvPolynomial.rename_X]; rfl

theorem totalDegree_weightLayerPoly_le (n w : ℕ) :
    (weightLayerPoly n w).totalDegree ≤ n := by
  unfold weightLayerPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ #S := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have := sum_le_card_nsmul S
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree) 1 fun i _ => by simp
    simpa only [smul_eq_mul, mul_one] using this
  have h2 : (∏ i ∈ univ \ S, (1 - MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤
      #(univ \ S) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_card_nsmul (univ \ S) _ 1 fun i _ => ?_).trans (by simp)
    exact (totalDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hcard := Finset.card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ, Fintype.card_fin] at hcard
  omega

theorem eval_weightLayerPoly (n w : ℕ) (a : Cslib.BitString n) :
    MvPolynomial.eval (boolPoint ℝ a) (weightLayerPoly n w) =
      if Cslib.BitString.weight a = w then 1 else 0 := by
  unfold weightLayerPoly
  rw [MvPolynomial.eval_sum]
  set T : Finset (Fin n) := univ.filter fun i => a i = true
  have hterm (S : Finset (Fin n)) :
      MvPolynomial.eval (boolPoint ℝ a)
        ((∏ i ∈ S, MvPolynomial.X i) * (∏ i ∈ univ \ S, (1 - MvPolynomial.X i))) =
        if S = T then 1 else 0 := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_prod]
    split_ifs with hST
    · subst hST
      have hp1 : (∏ i ∈ T, MvPolynomial.eval (boolPoint ℝ a) (MvPolynomial.X i)) = 1 :=
        prod_eq_one fun i hi => by
          have ha : a i = true := (mem_filter.1 hi).2
          simp [ha]
      have hp2 : (∏ i ∈ univ \ T,
          MvPolynomial.eval (boolPoint ℝ a) (1 - MvPolynomial.X i)) = 1 :=
        prod_eq_one fun i hi => by
          have ha : a i = false := by
            have := (mem_sdiff.1 hi).2
            simpa [T] using this
          simp [ha]
      rw [hp1, hp2, mul_one]
    · by_cases hsub : S ⊆ T
      · have hnot : ¬ T ⊆ S := fun hTS => hST (Subset.antisymm hsub hTS)
        obtain ⟨i, hiT, hiS⟩ := not_subset.1 hnot
        have hai : a i = true := (mem_filter.1 hiT).2
        have hzero : (∏ j ∈ univ \ S,
            MvPolynomial.eval (boolPoint ℝ a) (1 - MvPolynomial.X j)) = 0 :=
          prod_eq_zero (mem_sdiff.2 ⟨mem_univ i, hiS⟩) (by simp [hai])
        rw [hzero, mul_zero]
      · obtain ⟨i, hiS, hiT⟩ := not_subset.1 hsub
        have hai : a i = false := by simpa [T] using hiT
        have hzero : (∏ j ∈ S, MvPolynomial.eval (boolPoint ℝ a) (MvPolynomial.X j)) = 0 :=
          prod_eq_zero hiS (by simp [hai])
        rw [hzero, zero_mul]
  simp_rw [hterm]
  split_ifs with hw
  · rw [sum_eq_single T]
    · simp
    · intro S _ hST
      exact ite_eq_right_iff.2 fun h => (hST h).elim
    · intro hnot
      exact absurd (mem_powersetCard.2 ⟨subset_univ T, hw⟩) hnot
  · refine sum_eq_zero fun S hS => ite_eq_right_iff.2 ?_
    rintro rfl
    exact (hw (mem_powersetCard.1 hS).2).elim

/-- Exact symmetric torus polynomial of degree at most `n` representing any symmetric Boolean
function `f : {0, 1}^n → {0, 1}` with zero error. -/
noncomputable def exactSymTorusPoly {n : ℕ} (f : Cslib.BooleanFunction n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ w ∈ range (n + 1),
    MvPolynomial.C
      (if ∃ x : Cslib.BitString n, Cslib.BitString.weight x = w ∧ f x = true
        then (1 / 2 : ℝ) else 0) * weightLayerPoly n w

theorem isSymmetric_exactSymTorusPoly {n : ℕ} (f : Cslib.BooleanFunction n) :
    (exactSymTorusPoly f).IsSymmetric := by
  unfold exactSymTorusPoly
  rw [← isGroupSymmetricPoly_top_iff]
  refine IsGroupSymmetricPoly.sum _ fun w _ => IsGroupSymmetricPoly.mul
    (IsGroupSymmetricPoly.C _)
    ((isGroupSymmetricPoly_top_iff _).2 (isSymmetric_weightLayerPoly n w))

theorem totalDegree_exactSymTorusPoly_le {n : ℕ} (f : Cslib.BooleanFunction n) :
    (exactSymTorusPoly f).totalDegree ≤ n := by
  unfold exactSymTorusPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have := totalDegree_weightLayerPoly_le n w
    have hC : (MvPolynomial.C (if ∃ x : Cslib.BitString n,
        Cslib.BitString.weight x = w ∧ f x = true then (1 / 2 : ℝ) else 0) :
        MvPolynomial (Fin n) ℝ).totalDegree = 0 := MvPolynomial.totalDegree_C _
    omega)

theorem eval_exactSymTorusPoly {n : ℕ} {f : Cslib.BooleanFunction n}
    (hf : Cslib.BooleanFunction.IsSymmetric f) (a : Cslib.BitString n) :
    MvPolynomial.eval (boolPoint ℝ a) (exactSymTorusPoly f) =
      Cslib.BitString.bitVal ℝ (f a) / 2 := by
  unfold exactSymTorusPoly
  rw [MvPolynomial.eval_sum]
  have hmem : Cslib.BitString.weight a ∈ range (n + 1) :=
    mem_range.2 (Nat.lt_succ_of_le (Cslib.BitString.weight_le_length a))
  rw [sum_eq_single (Cslib.BitString.weight a)]
  · rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_weightLayerPoly, ite_eq_left rfl, mul_one]
    cases hfa : f a
    · have hnot : ¬ (∃ x : Cslib.BitString n, Cslib.BitString.weight x = Cslib.BitString.weight a ∧
          f x = true) := by
        rintro ⟨x, hwx, hfx⟩
        have := hf x a hwx
        simp [this, hfa] at hfx
      rw [ite_eq_right hnot, Cslib.BitString.bitVal_false, zero_div]
    · have hex : ∃ x : Cslib.BitString n, Cslib.BitString.weight x = Cslib.BitString.weight a ∧
          f x = true := ⟨a, rfl, hfa⟩
      rw [ite_eq_left hex, Cslib.BitString.bitVal_true]
  · intro w _ hne
    rw [MvPolynomial.eval_mul, eval_weightLayerPoly, ite_eq_right hne.symm, mul_zero]
  · intro hnot
    exact absurd hmem hnot

theorem isTorusApprox_exactSymTorusPoly {n : ℕ} {f : Cslib.BooleanFunction n}
    (hf : Cslib.BooleanFunction.IsSymmetric f) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) :
    IsTorusApprox (exactSymTorusPoly f) f ε :=
  ⟨hε0, hε4, fun _ => 0, fun a => by
    rw [eval_exactSymTorusPoly hf a, Int.cast_zero, zero_add, sub_self, abs_zero]
    exact hε0⟩

/-- The symmetric torus degree measure `μ(f)` (`main.tex:100`): the minimum total degree of a
symmetric torus polynomial approximating `f` within `1 / (20 * n)` error. -/
noncomputable def symTorusDegree {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ P : MvPolynomial (Fin n) ℝ,
    P.IsSymmetric ∧ P.totalDegree ≤ d ∧ IsTorusApprox P f (1 / (20 * (n : ℝ)))}

theorem one_div_twenty_mul_lt_quarter {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (20 * (n : ℝ)) < 1 / 4 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem symTorusDegree_le_of_exists {n : ℕ} {f : Cslib.BooleanFunction n} {d : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hsym : P.IsSymmetric) (hdeg : P.totalDegree ≤ d)
    (happ : IsTorusApprox P f (1 / (20 * (n : ℝ)))) :
    symTorusDegree f ≤ d :=
  Nat.sInf_le ⟨P, hsym, hdeg, happ⟩

theorem symTorusDegree_le_length {n : ℕ} (hn : 1 ≤ n) {f : Cslib.BooleanFunction n}
    (hf : Cslib.BooleanFunction.IsSymmetric f) :
    symTorusDegree f ≤ n :=
  symTorusDegree_le_of_exists (isSymmetric_exactSymTorusPoly f)
    (totalDegree_exactSymTorusPoly_le f)
    (isTorusApprox_exactSymTorusPoly hf (by positivity) (one_div_twenty_mul_lt_quarter hn))

theorem exists_sym_torus_approx_symTorusDegree {n : ℕ} (hn : 1 ≤ n)
    {f : Cslib.BooleanFunction n} (hf : Cslib.BooleanFunction.IsSymmetric f) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.IsSymmetric ∧ P.totalDegree ≤ symTorusDegree f ∧
      IsTorusApprox P f (1 / (20 * (n : ℝ))) :=
  Nat.sInf_mem (s := {d : ℕ | ∃ P : MvPolynomial (Fin n) ℝ,
    P.IsSymmetric ∧ P.totalDegree ≤ d ∧ IsTorusApprox P f (1 / (20 * (n : ℝ)))})
    ⟨n, ⟨exactSymTorusPoly f, isSymmetric_exactSymTorusPoly f,
      totalDegree_exactSymTorusPoly_le f,
      isTorusApprox_exactSymTorusPoly hf (by positivity) (one_div_twenty_mul_lt_quarter hn)⟩⟩

/-! ### 4. Integer base-`p` modular polynomial encodings and torus conversion -/

/-- Integer base-`p` modular polynomial approximation (`main.tex:348-350, 373-375, 530-532`):
`Q ∈ ℤ[x₁, ..., xₙ]` encodes `f` at scale `p ^ ℓ` and precision `e` if `e ≤ ℓ` and for every
`a ∈ {0, 1}^n` there exists `E ∈ [0, p ^ (ℓ - e)]` such that
`Q(a) ≡ f(a) * p ^ ℓ + E [ZMOD p ^ (ℓ + e)]`. -/
@[expose] def IsIntBaseApprox {n : ℕ} (p ℓ e : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (f : Cslib.BooleanFunction n) : Prop :=
  e ≤ ℓ ∧ ∀ a : Cslib.BitString n, ∃ E : ℤ,
    0 ≤ E ∧ E ≤ (p : ℤ) ^ (ℓ - e) ∧
    MvPolynomial.eval (boolPoint ℤ a) Q ≡
      Cslib.BitString.bitVal ℤ (f a) * (p : ℤ) ^ ℓ + E [ZMOD (p : ℤ) ^ (ℓ + e)]

private theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (Q : MvPolynomial σ R) :
    (Q.map φ).totalDegree ≤ Q.totalDegree := by
  classical
  refine Finset.sup_le fun d hd => MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hd
  exact MvPolynomial.mem_support_iff.2 fun h0 => hd (by rw [h0, map_zero])

private theorem eval_map_boolPoint {n : ℕ} (a : Cslib.BitString n) (Q : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.eval (boolPoint ℝ a) (Q.map (Int.castRingHom ℝ)) =
      (MvPolynomial.eval (boolPoint ℤ a) Q : ℝ) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp, boolPoint_apply, Int.cast_mul]
    congr 1
    cases a i <;> simp [Cslib.BitString.bitVal]

/-- Scale an integer polynomial `Q ∈ ℤ[x₁, ..., xₙ]` by `1 / (p ^ (ℓ + 1))` into `ℝ[x₁, ..., xₙ]`
(`main.tex:359, 553`). -/
noncomputable def scaleIntPolyToTorus {n : ℕ} (p ℓ : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (((p : ℝ) ^ (ℓ + 1))⁻¹) * Q.map (Int.castRingHom ℝ)

theorem totalDegree_scaleIntPolyToTorus_le {n : ℕ} (p ℓ : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    (scaleIntPolyToTorus p ℓ Q).totalDegree ≤ Q.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_map_le _ Q

theorem rename_scaleIntPolyToTorus {n : ℕ} (π : Equiv.Perm (Fin n)) (p ℓ : ℕ)
    (Q : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.rename π (scaleIntPolyToTorus p ℓ Q) =
      scaleIntPolyToTorus p ℓ (MvPolynomial.rename π Q) := by
  unfold scaleIntPolyToTorus
  rw [map_mul, MvPolynomial.rename_C, ← MvPolynomial.map_rename]

theorem isGroupSymmetric_scaleIntPolyToTorus {n : ℕ} {Γ : Subgroup (Equiv.Perm (Fin n))}
    (p ℓ : ℕ) {Q : MvPolynomial (Fin n) ℤ} (hQ : IsGroupSymmetricPoly Γ Q) :
    IsGroupSymmetricPoly Γ (scaleIntPolyToTorus p ℓ Q) :=
  IsGroupSymmetricPoly.mul (IsGroupSymmetricPoly.C _) (hQ.map _)

theorem isSymmetric_scaleIntPolyToTorus {n : ℕ} (p ℓ : ℕ) {Q : MvPolynomial (Fin n) ℤ}
    (hQ : Q.IsSymmetric) :
    (scaleIntPolyToTorus p ℓ Q).IsSymmetric :=
  (isGroupSymmetricPoly_top_iff _).1
    (isGroupSymmetric_scaleIntPolyToTorus p ℓ ((isGroupSymmetricPoly_top_iff _).2 hQ))

/-- Dividing an integer base-`p` encoding `Q` (`p ≥ 2`, `e ≥ 1`) by `p ^ (ℓ + 1)` gives a
`(1 / p)`-torus polynomial approximating `f` within error `1 / p ^ (e + 1)`. -/
theorem IsIntBaseApprox.toAlphaTorusApprox {n p ℓ e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    {Q : MvPolynomial (Fin n) ℤ} {f : Cslib.BooleanFunction n}
    (hQ : IsIntBaseApprox p ℓ e Q f) :
    IsAlphaTorusApprox (1 / (p : ℝ)) (scaleIntPolyToTorus p ℓ Q) f
      (1 / ((p : ℝ) ^ (e + 1))) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  refine ⟨by positivity, by rw [div_lt_one hp0]; linarith, by positivity, ?_⟩
  obtain ⟨heℓ, hpoint⟩ := hQ
  choose E hE0 hEle hmod using hpoint
  have hdvd (a : Cslib.BitString n) :
      ((p : ℤ) ^ (ℓ + 1)) ∣
        MvPolynomial.eval (boolPoint ℤ a) Q -
          (Cslib.BitString.bitVal ℤ (f a) * (p : ℤ) ^ ℓ + E a) := by
    have h1 : ((p : ℤ) ^ (ℓ + e)) ∣
        (Cslib.BitString.bitVal ℤ (f a) * (p : ℤ) ^ ℓ + E a) -
          MvPolynomial.eval (boolPoint ℤ a) Q :=
      Int.modEq_iff_dvd.1 (hmod a)
    have h2 : ((p : ℤ) ^ (ℓ + 1)) ∣ ((p : ℤ) ^ (ℓ + e)) :=
      pow_dvd_pow (p : ℤ) (by omega)
    simpa only [neg_sub] using (h2.trans h1).neg_right
  choose Z hZ using hdvd
  refine ⟨Z, fun a => ?_⟩
  have heval : MvPolynomial.eval (boolPoint ℝ a) (scaleIntPolyToTorus p ℓ Q) =
      (MvPolynomial.eval (boolPoint ℤ a) Q : ℝ) / ((p : ℝ) ^ (ℓ + 1)) := by
    unfold scaleIntPolyToTorus
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_map_boolPoint, inv_mul_eq_div]
  have hQeq : (MvPolynomial.eval (boolPoint ℤ a) Q : ℝ) =
      (Z a : ℝ) * (p : ℝ) ^ (ℓ + 1) +
        Cslib.BitString.bitVal ℝ (f a) * (p : ℝ) ^ ℓ + (E a : ℝ) := by
    have hZa := eq_add_of_sub_eq' (hZ a)
    have hcast : (MvPolynomial.eval (boolPoint ℤ a) Q : ℝ) =
        ((Cslib.BitString.bitVal ℤ (f a) * (p : ℤ) ^ ℓ + E a +
          (p : ℤ) ^ (ℓ + 1) * Z a : ℤ) : ℝ) := by
      rw [← hZa]
    have hb : (Cslib.BitString.bitVal ℤ (f a) : ℝ) = Cslib.BitString.bitVal ℝ (f a) := by
      cases f a <;> simp [Cslib.BitString.bitVal]
    push_cast at hcast
    rw [hb] at hcast
    linarith
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (ℓ + 1) := by positivity
  rw [heval, hQeq]
  have hdiff : ((Z a : ℝ) * (p : ℝ) ^ (ℓ + 1) +
        Cslib.BitString.bitVal ℝ (f a) * (p : ℝ) ^ ℓ + (E a : ℝ)) / ((p : ℝ) ^ (ℓ + 1)) -
      ((Z a : ℝ) + 1 / (p : ℝ) * Cslib.BitString.bitVal ℝ (f a)) =
      (E a : ℝ) / ((p : ℝ) ^ (ℓ + 1)) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hE0 a) hp_pow_pos.le)]
  have hER : (E a : ℝ) ≤ (p : ℝ) ^ (ℓ - e) := by exact_mod_cast hEle a
  have hpow_eq : (p : ℝ) ^ (ℓ + 1) = (p : ℝ) ^ (ℓ - e) * (p : ℝ) ^ (e + 1) := by
    rw [← pow_add, show ℓ - e + (e + 1) = ℓ + 1 by omega]
  rw [hpow_eq, div_mul_eq_div_div]
  have h1 : (E a : ℝ) / (p : ℝ) ^ (ℓ - e) ≤ 1 :=
    (div_le_one (by positivity)).2 hER
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- Specializing `IsIntBaseApprox.toAlphaTorusApprox` to `p = 2` (`e ≥ 2`) produces a standard
torus polynomial with error `1 / 2 ^ (e + 1) ≤ 1 / 8 < 1 / 4` (`main.tex:356-365`). -/
theorem IsIntBaseApprox.toTorusApprox {n ℓ e : ℕ} (he : 2 ≤ e)
    {Q : MvPolynomial (Fin n) ℤ} {f : Cslib.BooleanFunction n}
    (hQ : IsIntBaseApprox 2 ℓ e Q f) :
    IsTorusApprox (scaleIntPolyToTorus 2 ℓ Q) f (1 / ((2 : ℝ) ^ (e + 1))) := by
  have herr : (1 : ℝ) / ((2 : ℝ) ^ (e + 1)) < 1 / 4 := by
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (e + 1) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (e + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (isTorusApprox_iff_isAlphaTorusApprox_half _ _ herr).2
    (hQ.toAlphaTorusApprox le_rfl (by omega))

/-! ### 5. Theorem 2.1: symmetric torus polynomial degree lower bound for `AND_n` -/

/-- Any two `n`-bit strings of the same Hamming weight are related by a coordinate permutation. -/
private theorem exists_perm_of_weight_eq {n : ℕ} {a b : Cslib.BitString n}
    (hw : Cslib.BitString.weight a = Cslib.BitString.weight b) :
    ∃ π : Equiv.Perm (Fin n), b = a ∘ π := by
  let Sa : Finset (Fin n) := univ.filter fun i => a i = true
  let Sb : Finset (Fin n) := univ.filter fun i => b i = true
  have h1 : Fintype.card Sb = Fintype.card Sa := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hw.symm
  have h0 : Fintype.card ((univ \ Sb : Finset (Fin n))) =
      Fintype.card ((univ \ Sa : Finset (Fin n))) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset (subset_univ Sb),
      card_sdiff_of_subset (subset_univ Sa), card_univ, Fintype.card_fin]
    change n - Cslib.BitString.weight b = n - Cslib.BitString.weight a
    rw [hw]
  let e1 : Sb ≃ Sa := Fintype.equivOfCardEq h1
  let e0 : (univ \ Sb : Finset (Fin n)) ≃ (univ \ Sa : Finset (Fin n)) :=
    Fintype.equivOfCardEq h0
  let toFun : Fin n → Fin n := fun i =>
    if hi : i ∈ Sb then (e1 ⟨i, hi⟩).1 else (e0 ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩).1
  let invFun : Fin n → Fin n := fun j =>
    if hj : j ∈ Sa then (e1.symm ⟨j, hj⟩).1 else (e0.symm ⟨j, mem_sdiff.2 ⟨mem_univ j, hj⟩⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun i => by
    by_cases hi : i ∈ Sb
    · have hmem : toFun i ∈ Sa := by
        dsimp only [toFun]; rw [dite_eq_left hi]; exact (e1 ⟨i, hi⟩).2
      dsimp only [invFun]
      rw [dite_eq_left hmem]
      dsimp only [toFun]
      simp only [hi, ↓reduceDIte]
      exact congr_arg Subtype.val (e1.symm_apply_apply ⟨i, hi⟩)
    · have hmem : toFun i ∉ Sa := by
        dsimp only [toFun]
        rw [dite_eq_right hi]
        exact (mem_sdiff.1 (e0 ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩).2).2
      dsimp only [invFun]
      rw [dite_eq_right hmem]
      dsimp only [toFun]
      simp only [hi, ↓reduceDIte]
      exact congr_arg Subtype.val (e0.symm_apply_apply _)
  have hright : Function.RightInverse invFun toFun := fun j => by
    by_cases hj : j ∈ Sa
    · have hmem : invFun j ∈ Sb := by
        dsimp only [invFun]
        rw [dite_eq_left hj]
        exact (e1.symm ⟨j, hj⟩).2
      dsimp only [toFun]
      rw [dite_eq_left hmem]
      dsimp only [invFun]
      simp only [hj, ↓reduceDIte]
      exact congr_arg Subtype.val (e1.apply_symm_apply ⟨j, hj⟩)
    · have hmem : invFun j ∉ Sb := by
        dsimp only [invFun]
        rw [dite_eq_right hj]
        exact (mem_sdiff.1 (e0.symm ⟨j, mem_sdiff.2 ⟨mem_univ j, hj⟩⟩).2).2
      dsimp only [toFun]
      rw [dite_eq_right hmem]
      dsimp only [invFun]
      simp only [hj, ↓reduceDIte]
      exact congr_arg Subtype.val (e0.apply_symm_apply _)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, funext fun i => ?_⟩
  change b i = a (toFun i)
  by_cases hbi : b i = true
  · have hi : i ∈ Sb := mem_filter.2 ⟨mem_univ i, hbi⟩
    have hai : a (toFun i) = true := by
      simp only [toFun, hi, ↓reduceDIte]
      exact (mem_filter.1 (e1 ⟨i, hi⟩).2).2
    rw [hbi, hai]
  · have hi : i ∉ Sb := fun h => hbi (mem_filter.1 h).2
    have hai : ¬ a (toFun i) = true := by
      simp only [toFun, hi, ↓reduceDIte]
      intro ha_t
      exact (mem_sdiff.1 (e0 ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩).2).2
        (mem_filter.2 ⟨mem_univ _, ha_t⟩)
    simp only [Bool.not_eq_true] at hbi hai
    rw [hbi, hai]

theorem add_one_pow_ge_pow_add_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    n ^ (m + 1) + 1 ≤ (n + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc n ^ (m + 2) + 1 ≤ n ^ (m + 2) + n ^ (m + 1) + n + 1 := by omega
      _ = (n ^ (m + 1) + 1) * (n + 1) := by ring
      _ ≤ (n + 1) ^ (m + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) ih
      _ = (n + 1) ^ (m + 2) := (pow_succ (n + 1) (m + 1)).symm

/-- General form of **Theorem 2.1**: if `P ∈ ℝ[x₁, ..., xₙ]` (`n ≥ 1`)
is symmetric and approximates `AND_n` on the torus within error `ε < 1 / (2 * n)`, then
`n < (P.totalDegree + 1) ^ 2 * (Nat.log 2 (n + 1) + 1)`. -/
theorem sym_torus_approx_and_degree_lb_of_lt {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) ℝ} (hsym : P.IsSymmetric) {ε : ℝ}
    (happ : IsTorusApprox P (andFun n) ε) (hε : ε < 1 / (2 * (n : ℝ))) :
    n < (P.totalDegree + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) := by
  set d := P.totalDegree
  by_contra hle
  push Not at hle
  -- Step 1: univariate representation `q(weight x) = P(x)` via Minsky–Papert symmetrization.
  let g : Cslib.BitString n → ℝ := fun x => MvPolynomial.eval (boolPoint ℝ x) P
  have hg : g ∈ Cslib.BitString.lowDegree ℝ (Fin n) d :=
    Cslib.BitString.eval_mem_lowDegree (q := d) P le_rfl
  obtain ⟨q, hqdeg, hqavg⟩ := Cslib.BitString.exists_natDegree_le_eval_eq_layerAverage hg
  have hg_const {x y : Cslib.BitString n}
      (hw : Cslib.BitString.weight x = Cslib.BitString.weight y) : g x = g y := by
    obtain ⟨π, rfl⟩ := exists_perm_of_weight_eq hw
    change MvPolynomial.eval (boolPoint ℝ x) P = MvPolynomial.eval (boolPoint ℝ (x ∘ π)) P
    rw [boolPoint_comp, ← MvPolynomial.eval_rename, hsym π]
  have hrep (u : Fin (n + 1)) : ∃ a : Cslib.BitString n,
      Cslib.BitString.weight a = u.1 ∧ q.eval (u.1 : ℝ) = g a := by
    obtain ⟨a, ha⟩ := Cslib.BitString.weightLayer_nonempty (n := n) (Nat.le_of_lt_succ u.2)
    have hwa : Cslib.BitString.weight a = u.1 := Cslib.BitString.mem_weightLayer.1 ha
    refine ⟨a, hwa, ?_⟩
    rw [hqavg u.1 (by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ u.2),
      Cslib.BitString.layerAverage]
    have hne : ({x : Cslib.BitString n | Cslib.BitString.weight x = u.1} :
        Finset (Cslib.BitString n)).Nonempty := ⟨a, by simp [hwa]⟩
    rw [Finset.expect_eq_sum_div_card]
    have hsum : (∑ x ∈ ({x : Cslib.BitString n | Cslib.BitString.weight x = u.1} :
        Finset (Cslib.BitString n)), g x) =
        #({x : Cslib.BitString n | Cslib.BitString.weight x = u.1} :
          Finset (Cslib.BitString n)) • g a := by
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => hg_const ((mem_filter.1 hx).2.trans hwa.symm)
    rw [hsum, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne')]
  choose rep hrep_wt hrep_eval using hrep
  -- Step 2: pigeonhole construction of a `{0, ±1}` vector orthogonal to degrees `≤ d`.
  have hpow_bound (c : Fin n → Bool) (j : Fin (d + 1)) :
      (∑ k : Fin n, if c k then (k : ℕ) ^ j.1 else 0) < (n + 1) ^ (d + 1) := by
    have hk_le (k : Fin n) : (if c k then (k : ℕ) ^ j.1 else 0) ≤ n ^ d := by
      split_ifs
      · rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
        · rw [hk0]
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · rw [hj0, pow_zero]
            exact Nat.one_le_pow d n hn
          · rw [zero_pow hjpos.ne']
            exact Nat.zero_le _
        · calc (k : ℕ) ^ j.1 ≤ n ^ j.1 := Nat.pow_le_pow_left k.2.le j.1
            _ ≤ n ^ d := Nat.pow_le_pow_right hn (Nat.le_of_lt_succ j.2)
      · exact Nat.zero_le _
    calc (∑ k : Fin n, if c k then (k : ℕ) ^ j.1 else 0)
        ≤ ∑ _k : Fin n, n ^ d := Finset.sum_le_sum fun k _ => hk_le k
      _ = n * n ^ d := by simp [smul_eq_mul]
      _ = n ^ (d + 1) := (pow_succ' n d).symm
      _ < n ^ (d + 1) + 1 := Nat.lt_succ_self _
      _ ≤ (n + 1) ^ (d + 1) := add_one_pow_ge_pow_add_one hn d
  let Φ : (Fin n → Bool) → Fin (d + 1) → Fin ((n + 1) ^ (d + 1)) :=
    fun c j => ⟨∑ k : Fin n, if c k then (k : ℕ) ^ j.1 else 0, hpow_bound c j⟩
  have hcard_lt : Fintype.card (Fin (d + 1) → Fin ((n + 1) ^ (d + 1))) <
      Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← sq]
    have hlog : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (n + 1)
    calc (n + 1) ^ ((d + 1) ^ 2)
        < (2 ^ (Nat.log 2 (n + 1) + 1)) ^ ((d + 1) ^ 2) :=
          Nat.pow_lt_pow_left hlog (by positivity)
      _ = 2 ^ ((Nat.log 2 (n + 1) + 1) * (d + 1) ^ 2) := (pow_mul _ _ _).symm
      _ = 2 ^ ((d + 1) ^ 2 * (Nat.log 2 (n + 1) + 1)) := by rw [mul_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle
  obtain ⟨c₁, c₂, hc_ne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let v : ℕ → ℤ := fun k =>
    if hk : k < n then Cslib.BitString.bitVal ℤ (c₁ ⟨k, hk⟩) -
      Cslib.BitString.bitVal ℤ (c₂ ⟨k, hk⟩) else 0
  have hne_supp : ((range n).filter fun k => v k ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc_ne
    refine ⟨i.1, mem_filter.2 ⟨mem_range.2 i.2, ?_⟩⟩
    simp only [v, i.2, ↓reduceDIte]
    cases hc1 : c₁ i <;> cases hc2 : c₂ i <;> simp_all [Cslib.BitString.bitVal]
  let m : ℕ := ((range n).filter fun k => v k ≠ 0).max' hne_supp
  have hm_mem := max'_mem ((range n).filter fun k => v k ≠ 0) hne_supp
  have hm_lt : m < n := mem_range.1 (mem_filter.1 hm_mem).1
  have hvm_ne : v m ≠ 0 := (mem_filter.1 hm_mem).2
  have hv_above {k : ℕ} (hk : m < k) : v k = 0 := by
    by_cases hkn : k < n
    · by_contra hvk
      exact not_le_of_gt hk (le_max' _ k (mem_filter.2 ⟨mem_range.2 hkn, hvk⟩))
    · simp [v, hkn]
  have hv_abs (k : ℕ) : |(v k : ℝ)| ≤ 1 := by
    by_cases hkn : k < n
    · simp only [v, hkn, ↓reduceDIte]
      cases c₁ ⟨k, hkn⟩ <;> cases c₂ ⟨k, hkn⟩ <;> norm_num [Cslib.BitString.bitVal]
    · simp [v, hkn]
  have hvm_odd : v m = 1 ∨ v m = -1 := by
    simp only [v, hm_lt, ↓reduceDIte] at hvm_ne ⊢
    cases hc1 : c₁ ⟨m, hm_lt⟩ <;> cases hc2 : c₂ ⟨m, hm_lt⟩ <;>
      simp_all [Cslib.BitString.bitVal]
  have hv_moments (j : ℕ) (hj : j ≤ d) :
      (∑ k ∈ range (m + 1), (v k : ℝ) * (k : ℝ) ^ j) = 0 := by
    have hΦj := congr_arg (fun f => (f ⟨j, Nat.lt_succ_of_le hj⟩).1) hΦeq
    simp only [Φ] at hΦj
    have hsum_n : (∑ k ∈ range n, (v k : ℝ) * (k : ℝ) ^ j) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsplit : ∀ k : Fin n, (v k.1 : ℝ) * (k.1 : ℝ) ^ j =
          (if c₁ k then ((k.1 ^ j : ℕ) : ℝ) else 0) -
          (if c₂ k then ((k.1 ^ j : ℕ) : ℝ) else 0) := by
        intro k
        simp only [v, k.2, ↓reduceDIte]
        cases c₁ k <;> cases c₂ k <;> simp [Cslib.BitString.bitVal]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hcast : (∑ k : Fin n, if c₁ k then ((k.1 ^ j : ℕ) : ℝ) else 0) =
          ((∑ k : Fin n, if c₁ k then k.1 ^ j else 0 : ℕ) : ℝ) := by
        push_cast
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      have hcast2 : (∑ k : Fin n, if c₂ k then ((k.1 ^ j : ℕ) : ℝ) else 0) =
          ((∑ k : Fin n, if c₂ k then k.1 ^ j else 0 : ℕ) : ℝ) := by
        push_cast
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hcast, hcast2, hΦj, sub_self]
    rw [← hsum_n]
    refine Finset.sum_subset (range_mono (by omega : m + 1 ≤ n)) fun k _ hkm => ?_
    rw [mem_range, not_lt] at hkm
    rw [hv_above (by omega), Int.cast_zero, zero_mul]
  -- Step 3: shift `v` up to hit `n` so `γ_n = v_m ∈ {±1}` and `γ` annihilates `q`.
  let s : ℕ := n - m
  have hs_pos : 1 ≤ s := by omega
  let γ : Fin (n + 1) → ℤ := fun u => if u.1 < s then 0 else v (u.1 - s)
  have hγ_zero : γ 0 = 0 := by simp [γ, show (0 : ℕ) < s by omega]
  have hγ_last : γ (Fin.last n) = v m := by
    simp [γ, Fin.last, show ¬ n < s by omega, show n - s = m by omega]
  have hγ_l1 : (∑ u : Fin (n + 1), |(γ u : ℝ)|) ≤ (n : ℝ) := by
    rw [← Finset.add_sum_erase univ (fun u : Fin (n + 1) => |(γ u : ℝ)|) (mem_univ 0),
      hγ_zero, Int.cast_zero, abs_zero, zero_add]
    calc (∑ u ∈ univ.erase (0 : Fin (n + 1)), |(γ u : ℝ)|)
        ≤ ∑ _u ∈ univ.erase (0 : Fin (n + 1)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          simp only [γ]
          split_ifs
          · simp
          · exact hv_abs _
      _ = (n : ℝ) := by simp [card_erase_of_mem]
  have hγ_orth : (∑ u : Fin (n + 1), (γ u : ℝ) * q.eval (u.1 : ℝ)) = 0 := by
    let r : Polynomial ℝ := q.comp (Polynomial.X + Polynomial.C (s : ℝ))
    have hr_deg : r.natDegree ≤ d := by
      calc r.natDegree ≤ q.natDegree * (Polynomial.X + Polynomial.C (s : ℝ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul hqdeg (by
            exact Polynomial.natDegree_add_C.trans_le (by simp))
        _ = d := mul_one d
    have hr_vanish : (∑ k ∈ range (m + 1), (v k : ℝ) * r.eval (k : ℝ)) = 0 := by
      have heval (k : ℕ) : r.eval (k : ℝ) = ∑ j ∈ range (d + 1), r.coeff j * (k : ℝ) ^ j :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr_deg) (k : ℝ)
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hpull : (∑ k ∈ range (m + 1), (v k : ℝ) * (r.coeff j * (k : ℝ) ^ j)) =
          r.coeff j * ∑ k ∈ range (m + 1), (v k : ℝ) * (k : ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, hv_moments j (Nat.lt_succ_iff.1 (mem_range.1 hj)), mul_zero]
    dsimp only [γ]
    rw [Fin.sum_univ_eq_sum_range (fun u => ((if u < s then (0 : ℤ) else v (u - s) : ℤ) : ℝ) *
      q.eval (u : ℝ))]
    have hsplit := Finset.sum_range_add
      (fun u => ((if u < s then (0 : ℤ) else v (u - s) : ℤ) : ℝ) * q.eval (u : ℝ)) s (m + 1)
    rw [show s + (m + 1) = n + 1 by omega] at hsplit
    rw [hsplit]
    have hleft : (∑ u ∈ range s, ((if u < s then (0 : ℤ) else v (u - s) : ℤ) : ℝ) *
        q.eval (u : ℝ)) = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [mem_range.1 hu]
    have hright : (∑ k ∈ range (m + 1),
        ((if s + k < s then (0 : ℤ) else v (s + k - s) : ℤ) : ℝ) * q.eval ((s + k : ℕ) : ℝ)) =
        ∑ k ∈ range (m + 1), (v k : ℝ) * r.eval (k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlt : ¬ s + k < s := by omega
      rw [ite_eq_right hlt, Nat.add_sub_cancel_left]
      congr 1
      simp [r, Polynomial.eval_comp, add_comm]
    rw [hleft, zero_add, hright, hr_vanish]
  -- Step 4: compare inner products with the integer torus witness `Z` to derive `1 / 2 < 1 / 2`.
  obtain ⟨hε0, _, Z, hZ⟩ := happ
  let fval : Fin (n + 1) → ℝ := fun u => if u.1 = n then 1 / 2 else 0
  have hfval_eq (u : Fin (n + 1)) :
      Cslib.BitString.bitVal ℝ (andFun n (rep u)) / 2 = fval u := by
    by_cases hun : u.1 = n
    · have ht : andFun n (rep u) = true := andFun_eq_true_iff_weight.2 ((hrep_wt u).trans hun)
      simp [fval, hun, ht]
    · have hf : andFun n (rep u) = false :=
        andFun_of_weight_lt ((hrep_wt u).trans_lt (by omega))
      simp [fval, hun, hf]
  let δ : Fin (n + 1) → ℝ := fun u => q.eval (u.1 : ℝ) - ((Z (rep u) : ℝ) + fval u)
  have hδ_le (u : Fin (n + 1)) : |δ u| ≤ ε := by
    simpa only [δ, ← hfval_eq u, hrep_eval u] using hZ (rep u)
  let M_int : ℤ := 2 * (∑ u : Fin (n + 1), γ u * Z (rep u)) + γ (Fin.last n)
  have hM_ne : M_int ≠ 0 := by
    dsimp only [M_int]
    rw [hγ_last]
    rcases hvm_odd with h1 | hm1 <;> omega
  have hM_ge : (1 : ℝ) ≤ |(M_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |M_int| := Int.one_le_abs hM_ne
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hident : -(∑ u : Fin (n + 1), (γ u : ℝ) * δ u) = (M_int : ℝ) / 2 := by
    have hsum_δ : (∑ u : Fin (n + 1), (γ u : ℝ) * δ u) =
        (∑ u : Fin (n + 1), (γ u : ℝ) * q.eval (u.1 : ℝ)) -
          (∑ u : Fin (n + 1), (γ u : ℝ) * (Z (rep u) : ℝ)) -
          (∑ u : Fin (n + 1), (γ u : ℝ) * fval u) := by
      simp only [δ, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hfsum : (∑ u : Fin (n + 1), (γ u : ℝ) * fval u) = (γ (Fin.last n) : ℝ) / 2 := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [fval, Fin.last, div_eq_mul_inv]
      · intro u _ hu
        have hun : u.1 ≠ n := fun h => hu (Fin.ext h)
        simp [fval, hun]
      · simp
    rw [hsum_δ, hγ_orth, hfsum]
    simp only [M_int, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
    ring
  have hhalf_le : (1 : ℝ) / 2 ≤ |∑ u : Fin (n + 1), (γ u : ℝ) * δ u| := by
    have habs : |∑ u : Fin (n + 1), (γ u : ℝ) * δ u| = |(M_int : ℝ)| / 2 := by
      rw [← abs_neg, hident, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hub : |∑ u : Fin (n + 1), (γ u : ℝ) * δ u| < 1 / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    calc |∑ u : Fin (n + 1), (γ u : ℝ) * δ u|
        ≤ ∑ u : Fin (n + 1), |(γ u : ℝ) * δ u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : Fin (n + 1), |(γ u : ℝ)| * |δ u| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ u : Fin (n + 1), |(γ u : ℝ)| * ε :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hδ_le u) (abs_nonneg _)
      _ = (∑ u : Fin (n + 1), |(γ u : ℝ)|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hγ_l1 hε0
      _ < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hε hn_pos
      _ = 1 / 2 := by field_simp
  linarith

/-- **Theorem 2.1 (`\label{thm:symtoruslb}`, `main.tex:205-208`)**: every symmetric torus
polynomial approximating `AND_n` (`n ≥ 1`) within `1 / (20 * n)` error has degree `d` satisfying
`n < (d + 1) ^ 2 * (Nat.log 2 (n + 1) + 1)` (`d = Ω̃(√n)`). -/
theorem sym_torus_approx_and_degree_lb {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) ℝ} (hsym : P.IsSymmetric)
    (happ : IsTorusApprox P (andFun n) (1 / (20 * (n : ℝ)))) :
    n < (P.totalDegree + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine sym_torus_approx_and_degree_lb_of_lt hn hsym happ ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Corollary of Theorem 2.1 for the symmetric torus degree measure `μ(AND_n)`:
`n < (symTorusDegree (andFun n) + 1) ^ 2 * (Nat.log 2 (n + 1) + 1)`. -/
theorem symTorusDegree_and_lb {n : ℕ} (hn : 1 ≤ n) :
    n < (symTorusDegree (andFun n) + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) := by
  obtain ⟨P, hsym, hdeg, happ⟩ :=
    exists_sym_torus_approx_symTorusDegree hn (Cslib.isSymmetric_threshold n)
  exact (sym_torus_approx_and_degree_lb hn hsym happ).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdeg 1) 2))

/-! ### 6. Discussion Theorem (`main.tex:633-671`) and small-`n` boundary witness -/

/-- **Boundary witness (`README.md ## Formalization Notes`)**: for fixed `n ≥ 1` and sufficiently
small `0 < ε < min (1 / 4) ((1 / 2) ^ (n + 1))`, the exact monomial `(1 / 2) * ∏ i, X_i` has
degree `n < log₂(1 / ε) - 1` and approximates `AND_n` with `0 < ε` error, illustrating why the
Discussion Theorem (`main.tex:633-635, 669`) requires the Nisan–Szegedy regime bound on `n`. -/
theorem exists_torus_approx_and_deg_le_log_inv_eps_sub_one {n : ℕ} (_hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) (hε_small : ε < (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ (P : MvPolynomial (Fin n) ℝ) (ε' : ℝ),
      ε' < ε ∧ IsTorusApprox P (andFun n) ε' ∧
      (P.totalDegree : ℝ) < Real.logb 2 (1 / ε) - 1 := by
  let P : MvPolynomial (Fin n) ℝ := MvPolynomial.C (1 / 2 : ℝ) * ∏ i : Fin n, MvPolynomial.X i
  refine ⟨P, 0, hε0, ⟨le_rfl, by norm_num, fun _ => 0, fun a => ?_⟩, ?_⟩
  · simp only [P, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
      MvPolynomial.eval_X, boolPoint_apply, Int.cast_zero, zero_add]
    by_cases ha : ∀ i : Fin n, a i = true
    · have ht : andFun n a = true := andFun_eq_true_iff.2 ha
      rw [ht, Finset.prod_eq_one fun i _ => by simp [ha i]]
      norm_num
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      have hai : a i = false := Bool.eq_false_iff.2 hi
      have hf : andFun n a = false := by
        rw [← Bool.not_eq_true, andFun_eq_true_iff]
        intro hall
        exact hi (hall i)
      rw [hf, Finset.prod_eq_zero (mem_univ i) (by simp [hai])]
      norm_num
  · have hdeg : P.totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hC : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ n := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        have := sum_le_card_nsmul (univ : Finset (Fin n))
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree) 1 fun i _ => by simp
        simpa only [card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using this
      omega
    have hpow : (2 : ℝ) ^ ((n : ℝ) + 1) < 1 / ε := by
      have h1 : (2 : ℝ) ^ (n + 1 : ℕ) < 1 / ε := by
        rw [lt_div_iff₀ hε0, mul_comm]
        have : ε * (2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) :=
          mul_lt_mul_of_pos_right hε_small (by positivity)
        have hmul_one : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        linarith
      rwa [← Real.rpow_natCast (2 : ℝ) (n + 1), Nat.cast_add, Nat.cast_one] at h1
    have hlog : (n : ℝ) + 1 < Real.logb 2 (1 / ε) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).2 hpow
    have hdegR : (P.totalDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg
    linarith

/-- Core degree-vs-error exclusion for **Discussion Theorem (`main.tex:633-671`)**: if
`P ∈ ℝ[x₁, ..., xₙ]` approximates `AND_n` within error `ε' < (1 / 2) ^ (d + 1)` (`d = deg(P)`),
then `(1 - 4 * ε') * n ≤ 2 * d ^ 2`. -/
theorem torus_approx_and_nisan_szegedy_bound {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) ℝ} {ε' : ℝ} (happ : IsTorusApprox P (andFun n) ε')
    (hε'_pow : ε' < (1 / 2 : ℝ) ^ (P.totalDegree + 1)) :
    (1 - 4 * ε') * (n : ℝ) ≤ 2 * (P.totalDegree : ℝ) ^ 2 := by
  set d := P.totalDegree
  obtain ⟨hε'0, _, Z, hZ⟩ := happ
  by_cases hdn : n ≤ d
  · have hdR : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  push Not at hdn
  -- Step 1 (`main.tex:646`): normalize `Z` on Hamming weight `≤ d` by subtracting its degree-`≤ d`
  -- integer Möbius interpolant `Q₀`.
  let ind : Finset (Fin n) → Cslib.BitString n := fun T i => decide (i ∈ T)
  let cMob : Finset (Fin n) → ℤ := Cslib.BitString.subsetMobius (fun T => Z (ind T))
  let Q₀ : MvPolynomial (Fin n) ℤ :=
    ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ d),
      MvPolynomial.C (cMob S) * ∏ i ∈ S, MvPolynomial.X i
  have hQ₀_deg : Q₀.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
    have hcard : #S ≤ d := (mem_filter.1 hS).2
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C (cMob S) : MvPolynomial (Fin n) ℤ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hprod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree ≤ #S := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have := sum_le_card_nsmul S
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ).totalDegree) 1 fun i _ => by simp
      simpa only [smul_eq_mul, mul_one] using this
    omega
  let P₁ : MvPolynomial (Fin n) ℝ := P - Q₀.map (Int.castRingHom ℝ)
  have hP₁_deg : P₁.totalDegree ≤ d :=
    (totalDegree_sub_le _ _).trans
      (max_le le_rfl ((totalDegree_map_le _ Q₀).trans hQ₀_deg))
  let g₁ : Cslib.BitString n → ℝ := fun a => MvPolynomial.eval (boolPoint ℝ a) P₁
  have hg₁ : g₁ ∈ Cslib.BitString.lowDegree ℝ (Fin n) d :=
    Cslib.BitString.eval_mem_lowDegree (q := d) P₁ hP₁_deg
  let Z₁ : Cslib.BitString n → ℤ := fun a => Z a - MvPolynomial.eval (boolPoint ℤ a) Q₀
  have hZ₁_approx (a : Cslib.BitString n) :
      |g₁ a - ((Z₁ a : ℝ) + Cslib.BitString.bitVal ℝ (andFun n a) / 2)| ≤ ε' := by
    have hevalQ : MvPolynomial.eval (boolPoint ℝ a) (Q₀.map (Int.castRingHom ℝ)) =
        (MvPolynomial.eval (boolPoint ℤ a) Q₀ : ℝ) :=
      eval_map_boolPoint a Q₀
    have hsub : g₁ a - ((Z₁ a : ℝ) + Cslib.BitString.bitVal ℝ (andFun n a) / 2) =
        MvPolynomial.eval (boolPoint ℝ a) P -
          ((Z a : ℝ) + Cslib.BitString.bitVal ℝ (andFun n a) / 2) := by
      dsimp only [g₁, P₁, Z₁]
      rw [map_sub, hevalQ, Int.cast_sub]
      ring
    rw [hsub]
    exact hZ a
  have hZ₁_low {T : Finset (Fin n)} (hT : #T ≤ d) : Z₁ (ind T) = 0 := by
    have heval_ind : MvPolynomial.eval (boolPoint ℤ (ind T)) Q₀ = Z (ind T) := by
      simp only [Q₀, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_prod, MvPolynomial.eval_X, boolPoint_apply, ind]
      have hterm (S : Finset (Fin n)) :
          (∏ i ∈ S, Cslib.BitString.bitVal ℤ (decide (i ∈ T))) =
            if S ⊆ T then (1 : ℤ) else 0 := by
        split_ifs with hST
        · exact prod_eq_one fun i hi => by simp [hST hi]
        · obtain ⟨i, hiS, hiT⟩ := not_subset.1 hST
          exact prod_eq_zero hiS (by simp [hiT])
      simp_rw [hterm, mul_ite, mul_one, mul_zero, ← sum_filter]
      have hfilt : ((univ.filter fun S : Finset (Fin n) => #S ≤ d).filter (· ⊆ T)) =
          T.powerset := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_powerset]
        exact ⟨And.right, fun hST => ⟨(card_le_card hST).trans hT, hST⟩⟩
      rw [hfilt]
      exact Cslib.BitString.sum_powerset_subsetMobius (fun U => Z (ind U)) T
    simp only [Z₁, heval_ind, sub_self]
  -- Step 2 (`main.tex:647-659`): strong induction on `#T < n` via subcube Möbius cancellation.
  have hZ₁_below_n : ∀ w < n, ∀ T : Finset (Fin n), #T = w → Z₁ (ind T) = 0 := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hwn T hTw
      by_cases hwd : w ≤ d
      · exact hZ₁_low (hTw ▸ hwd)
      push Not at hwd
      obtain ⟨S₁, hS₁T, hS₁card⟩ := exists_subset_card_eq (s := T) (n := w - (d + 1)) (by omega)
      let Dset : Finset (Fin n) := T \ S₁
      have hDcard : #Dset = d + 1 := by
        rw [card_sdiff_of_subset hS₁T, hTw, hS₁card]
        omega
      let g₁' : Cslib.BitString n → ℝ :=
        fun x => g₁ (fun i => if i ∈ S₁ then true else x i)
      have hg₁' : g₁' ∈ Cslib.BitString.lowDegree ℝ (Fin n) d := by
        refine Cslib.BitString.comp_mem_lowDegree (fun i => ?_) hg₁
        by_cases hi : i ∈ S₁
        · simpa [hi] using Cslib.BitString.const_mem_lowDegree (R := ℝ) (ι := Fin n) 1
            (Cslib.BitString.bitVal ℝ true)
        · simpa [hi] using Cslib.BitString.bitVal_mem_lowDegree (R := ℝ) i
      have hmob_zero :
          Cslib.BitString.subsetMobius (fun U => g₁' (ind U)) Dset = 0 :=
        Cslib.BitString.subsetMobius_eq_zero_of_mem_lowDegree hg₁' (by omega)
      have hind_eq {U : Finset (Fin n)} (_hU : U ∈ Dset.powerset) :
          (fun i => if i ∈ S₁ then true else decide (i ∈ U)) = ind (S₁ ∪ U) := by
        funext i
        simp only [ind]
        by_cases hi : i ∈ S₁ <;> simp [hi]
      have hZ₁_sub {U : Finset (Fin n)} (hU : U ∈ Dset.powerset) (hne : U ≠ Dset) :
          Z₁ (ind (S₁ ∪ U)) = 0 := by
        have hUD : U ⊂ Dset := (mem_powerset.1 hU).ssubset_of_ne hne
        have hdisj : Disjoint S₁ U :=
          disjoint_of_subset_right (mem_powerset.1 hU) disjoint_sdiff_self_right
        have hcard_lt : #(S₁ ∪ U) < w := by
          rw [card_union_of_disjoint hdisj, hS₁card]
          have := card_lt_card hUD
          omega
        exact ih #(S₁ ∪ U) hcard_lt (hcard_lt.trans hwn) (S₁ ∪ U) rfl
      have hand_sub {U : Finset (Fin n)} (hU : U ∈ Dset.powerset) :
          andFun n (ind (S₁ ∪ U)) = false := by
        refine andFun_of_weight_lt ?_
        have hsub : S₁ ∪ U ⊆ T :=
          union_subset hS₁T ((mem_powerset.1 hU).trans sdiff_subset)
        have hwt : Cslib.BitString.weight (ind (S₁ ∪ U)) = #(S₁ ∪ U) := by
          simp only [Cslib.BitString.weight, ind, decide_eq_true_eq]
          congr 1
          ext i
          simp
        exact hwt.trans_lt ((card_le_card hsub).trans_lt (hTw ▸ hwn))
      have hZT_eq : (Z₁ (ind T) : ℝ) =
          -(∑ U ∈ Dset.powerset, (-1 : ℝ) ^ (#Dset - #U) *
            (g₁ (ind (S₁ ∪ U)) - ((Z₁ (ind (S₁ ∪ U)) : ℝ) +
              Cslib.BitString.bitVal ℝ (andFun n (ind (S₁ ∪ U))) / 2))) := by
        have hsum_g : (∑ U ∈ Dset.powerset, (-1 : ℝ) ^ (#Dset - #U) * g₁ (ind (S₁ ∪ U))) = 0 := by
          rw [← hmob_zero, Cslib.BitString.subsetMobius]
          refine Finset.sum_congr rfl fun U hU => ?_
          dsimp only [g₁']
          rw [hind_eq hU, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hsum_Z : (∑ U ∈ Dset.powerset, (-1 : ℝ) ^ (#Dset - #U) *
            ((Z₁ (ind (S₁ ∪ U)) : ℝ) +
              Cslib.BitString.bitVal ℝ (andFun n (ind (S₁ ∪ U))) / 2)) =
            (Z₁ (ind T) : ℝ) := by
          rw [Finset.sum_eq_single Dset]
          · rw [hand_sub (mem_powerset_self Dset), Cslib.BitString.bitVal_false, zero_div,
              add_zero, tsub_self, pow_zero, one_mul, union_sdiff_of_subset hS₁T]
          · intro U hU hne
            rw [hZ₁_sub hU hne, hand_sub hU, Int.cast_zero, Cslib.BitString.bitVal_false,
              zero_div, add_zero, mul_zero]
          · exact fun h => absurd (mem_powerset_self Dset) h
        simp only [mul_sub, Finset.sum_sub_distrib, hsum_g, hsum_Z, zero_sub, neg_neg]
      have habs_lt : |(Z₁ (ind T) : ℝ)| < 1 := by
        rw [hZT_eq, abs_neg]
        calc |∑ U ∈ Dset.powerset, (-1 : ℝ) ^ (#Dset - #U) *
              (g₁ (ind (S₁ ∪ U)) - ((Z₁ (ind (S₁ ∪ U)) : ℝ) +
                Cslib.BitString.bitVal ℝ (andFun n (ind (S₁ ∪ U))) / 2))|
            ≤ ∑ U ∈ Dset.powerset, |(-1 : ℝ) ^ (#Dset - #U) *
                (g₁ (ind (S₁ ∪ U)) - ((Z₁ (ind (S₁ ∪ U)) : ℝ) +
                  Cslib.BitString.bitVal ℝ (andFun n (ind (S₁ ∪ U))) / 2))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _U ∈ Dset.powerset, ε' := by
              refine Finset.sum_le_sum fun U _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact hZ₁_approx (ind (S₁ ∪ U))
          _ = ((2 : ℝ) ^ (d + 1)) * ε' := by
              rw [Finset.sum_const, card_powerset, hDcard, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
          _ < ((2 : ℝ) ^ (d + 1)) * ((1 / 2 : ℝ) ^ (d + 1)) :=
              mul_lt_mul_of_pos_left hε'_pow (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have hnat : (Z₁ (ind T)).natAbs < 1 := by
        have : ((Z₁ (ind T)).natAbs : ℝ) < 1 := by simpa using habs_lt
        exact_mod_cast this
      exact Int.natAbs_eq_zero.1 (by omega)
  -- Step 3 (`main.tex:660-670`): normalize `g₁` by `Z₁(1^n) + 1/2` and apply Nisan–Szegedy.
  let allTrue : Cslib.BitString n := fun _ => true
  let cTop : ℝ := (Z₁ allTrue : ℝ) + 1 / 2
  have hcTop_abs : (1 : ℝ) / 2 ≤ |cTop| := by
    have hne_odd : (2 * Z₁ allTrue + 1 : ℤ) ≠ 0 := by omega
    have hge1 : (1 : ℤ) ≤ |2 * Z₁ allTrue + 1| := Int.one_le_abs hne_odd
    have hge1R : (1 : ℝ) ≤ |((2 * Z₁ allTrue + 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hge1
    have hcTop_eq : cTop = ((2 * Z₁ allTrue + 1 : ℤ) : ℝ) / 2 := by
      simp only [cTop, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      ring
    rw [hcTop_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcTop_ne : cTop ≠ 0 := fun h => by linarith [hcTop_abs, show |cTop| = 0 by simp [h]]
  let pReal : Cslib.BitString n → ℝ := cTop⁻¹ • g₁
  have hpReal_deg : pReal ∈ Cslib.BitString.lowDegree ℝ (Fin n) d :=
    Submodule.smul_mem _ _ hg₁
  have hpReal_approx (a : Cslib.BitString n) :
      |pReal a - Cslib.BitString.bitVal ℝ (andFun n a)| ≤ 2 * ε' := by
    by_cases ha : Cslib.BitString.weight a = n
    · have ha_eq : a = allTrue := by
        have ht := andFun_eq_true_iff.1 (andFun_eq_true_iff_weight.2 ha)
        funext i
        exact ht i
      subst ha_eq
      have ht : andFun n allTrue = true := andFun_eq_true_iff.2 fun _ => rfl
      have hdiff : pReal allTrue - Cslib.BitString.bitVal ℝ (andFun n allTrue) =
          (g₁ allTrue - cTop) / cTop := by
        simp only [pReal, Pi.smul_apply, smul_eq_mul, ht, Cslib.BitString.bitVal_true]
        field_simp
      rw [hdiff, abs_div]
      have hnum : |g₁ allTrue - cTop| ≤ ε' := by
        simpa [cTop, ht] using hZ₁_approx allTrue
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcTop_abs).trans
        (by linarith)
    · have hlt : Cslib.BitString.weight a < n :=
        lt_of_le_of_ne (Cslib.BitString.weight_le_length a) ha
      let Ta : Finset (Fin n) := univ.filter fun i => a i = true
      have hind_Ta : ind Ta = a := by
        funext i
        simp [ind, Ta]
      have hZa0 : Z₁ a = 0 := by
        rw [← hind_Ta]
        exact hZ₁_below_n #Ta hlt Ta rfl
      have hf : andFun n a = false := andFun_of_weight_lt hlt
      have hnum : |g₁ a| ≤ ε' := by
        simpa [hZa0, hf] using hZ₁_approx a
      have hdiff : pReal a - Cslib.BitString.bitVal ℝ (andFun n a) = g₁ a / cTop := by
        simp [pReal, hf, div_eq_inv_mul]
      rw [hdiff, abs_div]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcTop_abs).trans
        (by linarith)
  have hns := Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree
    hpReal_deg hpReal_approx
  have hbs : Cslib.QueryComplexity.blockSensitivity (andFun n) = n := by
    rw [andFun, Cslib.QueryComplexity.blockSensitivity_threshold hn le_rfl]
    omega
  rw [hbs] at hns
  linarith

/-- **Discussion Theorem (`main.tex:633-635, 669`)**: for `n ≥ 1` and `0 < ε < 1 / 4` in the
Nisan–Szegedy regime `2 * (Real.logb 2 (1 / ε)) ^ 2 ≤ (1 - 4 * ε) * n`, any torus polynomial `P`
approximating `AND_n` within an error `ε' < ε` satisfies `Real.logb 2 (1 / ε) - 1 < P.totalDegree`.
-/
theorem torus_approx_and_degree_gt_log_inv_eps_sub_one {n : ℕ} (hn : 1 ≤ n)
    {ε ε' : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (hregime : 2 * (Real.logb 2 (1 / ε)) ^ 2 ≤ (1 - 4 * ε) * (n : ℝ))
    {P : MvPolynomial (Fin n) ℝ} (happ : IsTorusApprox P (andFun n) ε') (hε' : ε' < ε) :
    Real.logb 2 (1 / ε) - 1 < (P.totalDegree : ℝ) := by
  by_contra hle
  push Not at hle
  have h1 : (P.totalDegree : ℝ) + 1 ≤ Real.logb 2 (1 / ε) := by linarith
  have hpow : (2 : ℝ) ^ (P.totalDegree + 1 : ℕ) ≤ 1 / ε := by
    rw [← Real.rpow_natCast (2 : ℝ) (P.totalDegree + 1), Nat.cast_add, Nat.cast_one]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).1 h1
  have hε_le : ε ≤ (1 / 2 : ℝ) ^ (P.totalDegree + 1) := by
    have hmul : ε * (2 : ℝ) ^ (P.totalDegree + 1) ≤ 1 := (le_div_iff₀' hε0).1 hpow
    calc ε = ε * (2 : ℝ) ^ (P.totalDegree + 1) * (1 / 2 : ℝ) ^ (P.totalDegree + 1) := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 * (1 / 2 : ℝ) ^ (P.totalDegree + 1) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (1 / 2 : ℝ) ^ (P.totalDegree + 1) := one_mul _
  have hns := torus_approx_and_nisan_szegedy_bound hn happ (hε'.trans_le hε_le)
  have hdeg_lt : (P.totalDegree : ℝ) < Real.logb 2 (1 / ε) := by linarith
  have hsq_lt : (P.totalDegree : ℝ) ^ 2 < (Real.logb 2 (1 / ε)) ^ 2 :=
    sq_lt_sq.2 (by
      rw [abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) P.totalDegree])]
      exact hdeg_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-! ### 7. Conjectures 1.1 and 4.1 -/

/-- **Conjecture 1.1 (`\label{conj:2andlb}`, `main.tex:147-150`)**: any torus polynomial that
approximates `AND_n` within `1 / (20 * n)` error requires degree `ω(log n)`. -/
@[expose] def TorusAndSuperlogConjecture : Prop :=
  ∀ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : MvPolynomial (Fin n) ℝ,
    IsTorusApprox P (andFun n) (1 / (20 * (n : ℝ))) →
      C * Real.log (n : ℝ) ≤ (P.totalDegree : ℝ)

/-- **Conjecture 4.1 (`\label{conj:genandlb}`, `main.tex:564-567`)**: for every `α ∈ (0, 1)`, any
`α`-torus polynomial that approximates `AND_n` within `1 / (20 * n)` error requires degree
`ω(log n)`. -/
@[expose] def AlphaTorusAndSuperlogConjecture : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : MvPolynomial (Fin n) ℝ,
    IsAlphaTorusApprox α P (andFun n) (1 / (20 * (n : ℝ))) →
      C * Real.log (n : ℝ) ≤ (P.totalDegree : ℝ)

/-- Conjecture 4.1 implies Conjecture 1.1 via `α = 1 / 2`. -/
theorem torusAndSuperlogConjecture_of_alpha (h : AlphaTorusAndSuperlogConjecture) :
    TorusAndSuperlogConjecture := by
  intro C
  obtain ⟨N₀, hN₀⟩ := h (1 / 2) (by norm_num) (by norm_num) C
  refine ⟨max N₀ 1, fun n hn P hP => hN₀ n (le_of_max_le_left hn) P ?_⟩
  exact (isTorusApprox_iff_isAlphaTorusApprox_half P (andFun n)
    (one_div_twenty_mul_lt_quarter (le_of_max_le_right hn))).1 hP

end Papers.arxiv_2607_10236
