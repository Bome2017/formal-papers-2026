module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13034.AldousDiaconis
public import Papers.arxiv_2606_13034.GroupWalk
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite

/-!
# Diaconis--Shahshahani Upper Bound Lemma on Finite Groups

This module formalizes Section 1.2.2 (`lem:upper-bound`, `main.tex:323-359`) of Kataria et al.
(`arXiv:2606.13034`): the group Fourier transform of a probability measure, the convolution
theorem, the Plancherel identity on finite groups, and the Diaconis--Shahshahani Upper Bound
Lemma, built directly on `TauCeti.RepresentationTheory.CharacterTable.Table` and
`TauCeti.Analysis.InnerProductSpace.Positive.Definite`.

It also records a basis-independent disproof (`topToRandom_fourier_eq_refuted`) of the
misattributed equation `eq:fourier-decay` (`main.tex:353`), which assigns the random-transpositions
Fourier formula to the top-to-random shuffle on $S_n$ (failing already for $S_3$).

## Main definitions

* `Papers.arxiv_2606_13034.irrepDegree`: degree $d_\rho$ of the $i$-th irreducible complex
  representation of a finite group $G$.
* `Papers.arxiv_2606_13034.unitaryIrrep`: unitary matrix model $\rho_i : G \to U(d_i)$ of the
  $i$-th irreducible representation of $G$.
* `Papers.arxiv_2606_13034.trivialIrrepIdx`: index of the trivial representation of $G$.
* `Papers.arxiv_2606_13034.groupFourierTransform`: matrix-valued Fourier transform
  $\hat{f}(\rho) = \sum_{g \in G} f(g)\,\rho(g)$.
* `Papers.arxiv_2606_13034.pmfFourierTransform`: Fourier transform $\hat{P}(\rho)$ of a `PMF G`.
* `Papers.arxiv_2606_13034.hsNormSq`: squared Hilbert--Schmidt norm $\|M\|_{\mathrm{HS}}^2$.

## Main results

* `Papers.arxiv_2606_13034.pmfFourierTransform_groupConv`:
  $\widehat{P * Q}(\rho) = \hat{P}(\rho)\,\hat{Q}(\rho)$ and
  $\widehat{T^{*k}}(\rho) = \hat{T}(\rho)^k$.
* `Papers.arxiv_2606_13034.plancherel_finite_group`:
  $\sum_\rho d_\rho \|\hat{f}(\rho)\|_{\mathrm{HS}}^2 = |G| \sum_{g \in G} |f(g)|^2$.
* `Papers.arxiv_2606_13034.diaconis_shahshahani_upper_bound`: Lemma 1 (`lem:upper-bound`,
  `main.tex:340-348`):
  $\|T^{*k} - U\|_{\mathrm{TV}}^2 \le \frac{1}{4}\sum_{\rho \neq \mathrm{triv}}
  d_\rho \|\hat{T}(\rho)^k\|_{\mathrm{HS}}^2$.
* `Papers.arxiv_2606_13034.topToRandom_fourier_eq_refuted`: disproof of `eq:fourier-decay`
  (`main.tex:353`) for the top-to-random shuffle on $S_3$.
-/

public section

open scoped ENNReal Matrix ComplexConjugate Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Probability Cslib.Probability.PMF

/-- Canonical `Invertible (Nat.card G : ℂ)` instance for any finite group `G`. -/
@[instance_reducible]
private noncomputable def cardInvertible (G : Type*) [Group G] [Fintype G] :
    Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Degree `d_i` of the `i`-th complex irreducible representation of a finite group `G`. -/
noncomputable def irrepDegree (G : Type*) [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) : ℕ :=
  let _ := cardInvertible G
  TauCeti.characterDegree ℂ (G := G) i

/-- Matrix-valued Fourier transform `f̂(ρ) = ∑ g : G, f g • ρ g` (`main.tex:328`). -/
noncomputable def groupFourierTransform {G : Type*} [Fintype G] {d : ℕ}
    (f : G → ℂ) (ρ : G → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, f g • ρ g

/-- Fourier transform of a probability mass function `P : PMF G`. -/
noncomputable def pmfFourierTransform {G : Type*} [Fintype G] {d : ℕ}
    (P : PMF G) (ρ : G → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  groupFourierTransform (fun g => ((P g).toReal : ℂ)) ρ

/-- Squared Hilbert--Schmidt (Frobenius) norm `‖M‖_HS² = ∑ i j, ‖M i j‖²`. -/
noncomputable def hsNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2

theorem hsNormSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hsNormSq M := by
  unfold hsNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNormSq_eq_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq M = 0 ↔ M = 0 := by
  unfold hsNormSq
  constructor
  · intro h
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin d)), ∑ b : Fin d, ‖M a b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin d)), ‖M i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
    have h3 : ‖M i j‖ = 0 := sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
    exact norm_eq_zero.mp h3
  · rintro rfl
    simp

/-- Complex cast of `hsNormSq M` equals `Matrix.trace (M * Mᴴ)`. -/
theorem ofReal_hsNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (hsNormSq M : ℂ) = Matrix.trace (M * Mᴴ) := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_pow, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Convolution theorem for `pmfFourierTransform` (`main.tex:333-337`). -/
theorem pmfFourierTransform_groupConv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (P Q : PMF G) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    pmfFourierTransform (groupConv P Q) ρ =
      pmfFourierTransform P ρ * pmfFourierTransform Q ρ := by
  unfold pmfFourierTransform groupFourierTransform
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
  have hrhs :
      ∑ u : G, ∑ h : G, (((P u).toReal : ℂ) * ((Q h).toReal : ℂ)) • ρ (u * h) =
        ∑ h : G, ∑ g : G, (((P (g * h⁻¹)).toReal : ℂ) * ((Q h).toReal : ℂ)) • ρ g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun u => ?_
    simp
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [groupConv_apply_toReal, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.ofReal_mul]

/-- Iterated convolution theorem: `(T^{*k})^(ρ) = T̂(ρ)^k` (`main.tex:337`). -/
theorem pmfFourierTransform_convPow {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (T : PMF G) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    pmfFourierTransform (convPow T k) ρ = pmfFourierTransform T ρ ^ k := by
  induction k with
  | zero =>
    unfold pmfFourierTransform groupFourierTransform
    rw [convPow_zero, pow_zero, Finset.sum_eq_single (1 : G)]
    · simp [PMF.pure_apply]
    · intro g _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  | succ k ih =>
    rw [convPow_succ, pmfFourierTransform_groupConv, ih, pow_succ]

/-! ### Unitarization of Complex Irreducible Representations -/

/-- Unitarize any finite-dimensional complex representation on `Fin d → ℂ` via Weyl's unitary
trick (`TauCeti.exists_continuousLinearEquiv_inner_map_map`). -/
private lemma exists_unitary_matrix_model {G : Type*} [Group G] [Finite G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) :
    ∃ U : G →* Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, (U g)ᴴ = U g⁻¹) ∧ (∀ g : G, Matrix.trace (U g) = ρ.character g) := by
  let _ : Fintype G := Fintype.ofFinite G
  let E := EuclideanSpace ℂ (Fin d)
  let e₀ : (Fin d → ℂ) ≃ₗ[ℂ] E := (EuclideanSpace.equiv (Fin d) ℂ).symm
  let L : G → E →L[ℂ] E := fun g =>
    (e₀.toLinearMap.comp ((ρ g).comp e₀.symm.toLinearMap)).toContinuousLinearMap
  have hL_one : L 1 = ContinuousLinearMap.id ℂ E := by
    ext v i; simp [L]
  have hL_mul : ∀ g h : G, L (g * h) = (L g).comp (L h) := by
    intro g h
    ext v i
    simp [L, map_mul]
  let S : E →L[ℂ] E := ∑ g : G, (L g).adjoint.comp (L g)
  have hS_inner : ∀ x y : E, inner ℂ (S x) y = ∑ g : G, inner ℂ (L g x) (L g y) := by
    intro x y
    simp only [S, sum_apply, ContinuousLinearMap.comp_apply,
      sum_inner, ContinuousLinearMap.adjoint_inner_left]
  have hS_symm : (S : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    change inner ℂ (S x) y = inner ℂ x (S y)
    rw [hS_inner, ← inner_conj_symm x (S y), hS_inner, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [inner_conj_symm]
  have hS_pos : ∀ v : E, v ≠ 0 → 0 < RCLike.re (inner ℂ (S v) v) := by
    intro v hv
    rw [hS_inner, map_sum]
    have hterm : ∀ g : G, 0 ≤ RCLike.re (inner ℂ (L g v) (L g v)) := fun g => by
      rw [inner_self_eq_norm_sq]; exact sq_nonneg _
    have h1 : 0 < RCLike.re (inner ℂ (L 1 v) (L 1 v)) := by
      rw [hL_one, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun g _ => hterm g) (Finset.mem_univ (1 : G)))
  obtain ⟨A, hA⟩ := TauCeti.exists_continuousLinearEquiv_inner_map_map S hS_symm hS_pos
  let T : G → E →L[ℂ] E := fun g =>
    (A.symm : E →L[ℂ] E).comp ((L g).comp (A : E →L[ℂ] E))
  have hT_one : T 1 = ContinuousLinearMap.id ℂ E := by
    ext v; simp [T, hL_one]
  have hT_mul : ∀ g h : G, T (g * h) = (T g).comp (T h) := by
    intro g h
    ext v
    simp [T, hL_mul]
  have hT_inner : ∀ (g : G) (x y : E), inner ℂ (T g x) (T g y) = inner ℂ x y := by
    intro g x y
    rw [← hA (T g x) (T g y), hS_inner]
    have hsimp : ∀ h : G, L h (A (T g x)) = L (h * g) (A x) := by
      intro h; simp [T, hL_mul]
    have hsimp' : ∀ h : G, L h (A (T g y)) = L (h * g) (A y) := by
      intro h; simp [T, hL_mul]
    simp_rw [hsimp, hsimp']
    have hreindex := Fintype.sum_equiv (Equiv.mulRight g)
      (fun h : G => inner ℂ (L (h * g) (A x)) (L (h * g) (A y)))
      (fun h : G => inner ℂ (L h (A x)) (L h (A y)))
      (fun _ => rfl)
    rw [hreindex, ← hS_inner, hA]
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let Ufun : G → Matrix (Fin d) (Fin d) ℂ := fun g =>
    LinearMap.toMatrix b.toBasis b.toBasis (T g : E →ₗ[ℂ] E)
  let U : G →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := Ufun
      map_one' := by
        simp only [Ufun, hT_one, ContinuousLinearMap.coe_id]
        exact LinearMap.toMatrix_id (v₁ := b.toBasis)
      map_mul' := fun g h => by
        simp only [Ufun, hT_mul]
        exact LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis
          (T g : E →ₗ[ℂ] E) (T h : E →ₗ[ℂ] E) }
  refine ⟨U, ?_, ?_⟩
  · intro g
    ext i j
    have hentry : ∀ (h : G) (r c : Fin d), U h r c = inner ℂ (b r) (T h (b c)) := by
      intro h r c
      change LinearMap.toMatrix b.toBasis b.toBasis (T h : E →ₗ[ℂ] E) r c = _
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      rfl
    rw [Matrix.conjTranspose_apply, hentry g j i, hentry g⁻¹ i j, RCLike.star_def,
      inner_conj_symm]
    have hinv : inner ℂ (T g (b i)) (b j) = inner ℂ (T g⁻¹ (T g (b i))) (T g⁻¹ (b j)) :=
      (hT_inner g⁻¹ (T g (b i)) (b j)).symm
    rw [hinv]
    have hcancel : T g⁻¹ (T g (b i)) = b i := by
      change ((T g⁻¹).comp (T g)) (b i) = b i
      rw [← hT_mul, inv_mul_cancel, hT_one, ContinuousLinearMap.id_apply]
    rw [hcancel]
  · intro g
    change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis (T g : E →ₗ[ℂ] E)) =
      LinearMap.trace ℂ (Fin d → ℂ) (ρ g)
    rw [← LinearMap.trace_eq_matrix_trace]
    let Φ : (Fin d → ℂ) ≃ₗ[ℂ] E := e₀.trans A.symm.toLinearEquiv
    have hconj : (T g : E →ₗ[ℂ] E) = Φ.conj (ρ g) := by
      ext v i
      simp [T, L, Φ, LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj']

/-- Unitary matrix model of the `i`-th complex irreducible representation of `G`. -/
noncomputable def unitaryIrrep (G : Type*) [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) :
    G →* Matrix (Fin (irrepDegree G i)) (Fin (irrepDegree G i)) ℂ :=
  let _ := cardInvertible G
  (exists_unitary_matrix_model (TauCeti.irreducibleRepresentation ℂ (G := G) i)).choose

theorem unitaryIrrep_conjTranspose {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    (unitaryIrrep G i g)ᴴ = unitaryIrrep G i g⁻¹ := by
  let _ := cardInvertible G
  exact (exists_unitary_matrix_model
    (TauCeti.irreducibleRepresentation ℂ (G := G) i)).choose_spec.1 g

theorem unitaryIrrep_conjTranspose_mul_self {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    (unitaryIrrep G i g)ᴴ * unitaryIrrep G i g = 1 := by
  rw [unitaryIrrep_conjTranspose, ← map_mul, inv_mul_cancel, map_one]

private theorem unitaryIrrep_trace_eq_character {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    Matrix.trace (unitaryIrrep G i g) =
      (let _ := cardInvertible G; TauCeti.irreducibleCharacter ℂ (G := G) i g) := by
  let _ := cardInvertible G
  have h :=
    (exists_unitary_matrix_model
      (TauCeti.irreducibleRepresentation ℂ (G := G) i)).choose_spec.2 g
  exact h.trans (congrFun (TauCeti.character_irreducibleRepresentation ℂ (G := G) i) g)

/-- Index of the trivial representation in `Fin (Nat.card (ConjClasses G))`. -/
noncomputable def trivialIrrepIdx (G : Type*) [Group G] [Fintype G] :
    Fin (Nat.card (ConjClasses G)) :=
  let _ := cardInvertible G
  (TauCeti.exists_irreducibleCharacter_eq_one (k := ℂ) (G := G)).choose

private theorem trivialIrrepIdx_character {G : Type*} [Group G] [Fintype G] (g : G) :
    (let _ := cardInvertible G;
      TauCeti.irreducibleCharacter ℂ (G := G) (trivialIrrepIdx G) g) = 1 := by
  let _ := cardInvertible G
  exact congrFun (TauCeti.exists_irreducibleCharacter_eq_one (k := ℂ) (G := G)).choose_spec g

theorem irrepDegree_trivial {G : Type*} [Group G] [Fintype G] :
    irrepDegree G (trivialIrrepIdx G) = 1 := by
  let _ := cardInvertible G
  have h1 : (irrepDegree G (trivialIrrepIdx G) : ℂ) = 1 := by
    have hchar := trivialIrrepIdx_character (G := G) 1
    have hone := TauCeti.irreducibleCharacter_one ℂ (G := G) (trivialIrrepIdx G)
    exact hone.symm.trans hchar
  exact_mod_cast h1

theorem unitaryIrrep_trivial_apply {G : Type*} [Group G] [Fintype G] (g : G) :
    unitaryIrrep G (trivialIrrepIdx G) g = 1 := by
  have hdeg : irrepDegree G (trivialIrrepIdx G) = 1 := irrepDegree_trivial (G := G)
  have htr : Matrix.trace (unitaryIrrep G (trivialIrrepIdx G) g) = 1 := by
    rw [unitaryIrrep_trace_eq_character, trivialIrrepIdx_character (G := G)]
  ext a b
  have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
  have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst ha; subst hb
  have hsum : Matrix.trace (unitaryIrrep G (trivialIrrepIdx G) g) =
      unitaryIrrep G (trivialIrrepIdx G) g ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [Matrix.trace]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (irrepDegree G (trivialIrrepIdx G)))]
    · rfl
    · intro x _ hx; exact (hx (Fin.ext (by omega))).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [← hsum, htr]
  simp

/-! ### Finite-Group Plancherel Identity and Upper Bound Lemma -/

private lemma hsNormSq_groupFourierTransform_eq_sum_character {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (f : G → ℂ) :
    (hsNormSq (groupFourierTransform f (unitaryIrrep G i)) : ℂ) =
      ∑ g : G, ∑ h : G, f g * star (f h) *
        (let _ := cardInvertible G; TauCeti.irreducibleCharacter ℂ (G := G) i (g * h⁻¹)) := by
  rw [ofReal_hsNormSq, groupFourierTransform]
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.conjTranspose_smul, smul_mul_smul_comm,
    unitaryIrrep_conjTranspose, ← map_mul]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, unitaryIrrep_trace_eq_character]

/-- **Plancherel identity on finite groups**:
$\sum_\rho d_\rho \|\hat{f}(\rho)\|_{\mathrm{HS}}^2 = |G| \sum_{g \in G} |f(g)|^2$. -/
theorem plancherel_finite_group {G : Type*} [Group G] [Fintype G] (f : G → ℂ) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
        (irrepDegree G i : ℝ) * hsNormSq (groupFourierTransform f (unitaryIrrep G i)) =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
  classical
  let _ := cardInvertible G
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    hsNormSq_groupFourierTransform_eq_sum_character]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ g : G, ∑ i : Fin (Nat.card (ConjClasses G)), ∑ h : G,
          (irrepDegree G i : ℂ) * (f g * star (f h) * TauCeti.irreducibleCharacter ℂ i (g * h⁻¹)) =
        ∑ g : G, ∑ h : G, f g * star (f h) *
          ∑ i : Fin (Nat.card (ConjClasses G)),
            TauCeti.irreducibleCharacter ℂ i (g * h⁻¹) * TauCeti.irreducibleCharacter ℂ i 1⁻¹ := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hone : TauCeti.irreducibleCharacter ℂ (G := G) i 1⁻¹ = (irrepDegree G i : ℂ) := by
      rw [inv_one, TauCeti.irreducibleCharacter_one]; rfl
    rw [hone]
    ring
  rw [hswap]
  have hcol : ∀ g h : G,
      ∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.irreducibleCharacter ℂ (G := G) i (g * h⁻¹) *
            TauCeti.irreducibleCharacter ℂ (G := G) i 1⁻¹ =
        if g = h then (Fintype.card G : ℂ) else 0 := by
    intro g h
    have htab := TauCeti.sum_characterTable_mul_characterTable_inv (k := ℂ) (g * h⁻¹) (1 : G)
    simp only [TauCeti.characterTable_apply] at htab
    rw [htab]
    have hconj : IsConj (g * h⁻¹) (1 : G) ↔ g = h := by
      constructor
      · rintro ⟨c, hc⟩
        have h1 : g * h⁻¹ = 1 := by simpa using hc.symm
        exact mul_inv_eq_one.mp h1
      · rintro rfl; simp
    by_cases hgh : g = h
    · subst hgh
      have hc : IsConj (g * g⁻¹) (1 : G) := by simp
      rw [ite_eq_left hc, ite_eq_left rfl]
      have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have hsub : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext x
          simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff,
            ConjClasses.mk_eq_mk_iff_isConj]
          constructor
          · rintro ⟨c, hc⟩; simpa using hc.symm
          · rintro rfl; exact IsConj.refl 1
        rw [hsub, Nat.card_eq_fintype_card]
        simp
      rw [mul_inv_cancel, hcard1, Nat.cast_one, div_one, Nat.card_eq_fintype_card]
    · have hnc : ¬ IsConj (g * h⁻¹) (1 : G) := fun hc => hgh (hconj.mp hc)
      rw [ite_eq_right hnc, ite_eq_right hgh]
  simp_rw [hcol]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · rw [ite_eq_left rfl, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, mul_comm]
  · intro h _ hne
    rw [ite_eq_right (Ne.symm hne), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The Fourier transform of the uniform distribution vanishes at every nontrivial irrep. -/
theorem pmfFourierTransform_uniform_eq_zero {G : Type*} [Group G] [Fintype G]
    {i : Fin (Nat.card (ConjClasses G))} (hi : i ≠ trivialIrrepIdx G) :
    pmfFourierTransform (PMF.uniformOfFintype G) (unitaryIrrep G i) = 0 := by
  let _ := cardInvertible G
  rw [← hsNormSq_eq_zero_iff]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, pmfFourierTransform, hsNormSq_groupFourierTransform_eq_sum_character]
  have hval : ∀ g : G, (((PMF.uniformOfFintype G) g).toReal : ℂ) = (Fintype.card G : ℂ)⁻¹ := by
    intro g
    simp [PMF.uniformOfFintype_apply]
  simp_rw [hval]
  have hsum_char : ∑ g : G, TauCeti.irreducibleCharacter ℂ (G := G) i g = 0 := by
    have horth := TauCeti.card_inv_mul_sum_characterTable_mul_conj (G := G) i (trivialIrrepIdx G)
    rw [ite_eq_right hi] at horth
    have htriv : ∀ x : G,
        TauCeti.irreducibleCharacter ℂ (G := G) (trivialIrrepIdx G) x = 1 :=
      fun x => trivialIrrepIdx_character (G := G) x
    simp only [TauCeti.characterTable_apply, htriv, map_one, mul_one] at horth
    have hcard_ne : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (mul_eq_zero.mp horth).resolve_left hcard_ne
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← Finset.mul_sum]
  have hreindex := Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g))
    (fun h : G => TauCeti.irreducibleCharacter ℂ (G := G) i (g * h⁻¹))
    (fun x : G => TauCeti.irreducibleCharacter ℂ (G := G) i x)
    (fun _ => rfl)
  rw [hreindex, hsum_char, mul_zero]

/-- **Lemma 1 (Diaconis--Shahshahani Upper Bound Lemma; `lem:upper-bound`, `main.tex:340-348`)**:
For any finite group $G$, probability measure $T$ on $G$, and step count $k \ge 0$,
$$\|T^{*k} - U\|_{\mathrm{TV}}^2 \le \frac{1}{4} \sum_{\rho \neq \mathrm{trivial}}
  d_\rho \|\hat{T}(\rho)^k\|_{\mathrm{HS}}^2.$$ -/
theorem diaconis_shahshahani_upper_bound {G : Type*} [Group G] [Fintype G]
    (T : PMF G) (k : ℕ) :
    dist (convPow T k) (PMF.uniformOfFintype G) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i ∈ Finset.univ.erase (trivialIrrepIdx G),
        (irrepDegree G i : ℝ) *
          hsNormSq (pmfFourierTransform T (unitaryIrrep G i) ^ k) := by
  let f : G → ℂ := fun g =>
    (((convPow T k g).toReal - ((PMF.uniformOfFintype G) g).toReal : ℝ) : ℂ)
  have hcs :
      dist (convPow T k) (PMF.uniformOfFintype G) ^ 2 ≤
        (1 / 4 : ℝ) * ((Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2) := by
    rw [dist_eq, div_pow]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
      (f := fun g : G => |((convPow T k g).toReal - ((PMF.uniformOfFintype G) g).toReal)|)
    simp only [Finset.card_univ, sq_abs] at hsq
    have hnorm : ∀ g : G, ‖f g‖ ^ 2 =
        ((convPow T k g).toReal - ((PMF.uniformOfFintype G) g).toReal) ^ 2 := fun g => by
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    linarith
  rw [← plancherel_finite_group f] at hcs
  have htriv_zero : groupFourierTransform f (unitaryIrrep G (trivialIrrepIdx G)) = 0 := by
    unfold groupFourierTransform
    simp_rw [unitaryIrrep_trivial_apply, ← Finset.sum_smul]
    have hsum_zero : ∑ g : G, f g = 0 := by
      simp only [f, ← Complex.ofReal_sum, Finset.sum_sub_distrib]
      have hp : ∑ g : G, (convPow T k g).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← (convPow T k).tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun g _ => (convPow T k).apply_ne_top g]
      have hu : ∑ g : G, ((PMF.uniformOfFintype G) g).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← (PMF.uniformOfFintype G).tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun g _ => (PMF.uniformOfFintype G).apply_ne_top g]
      rw [hp, hu, sub_self, Complex.ofReal_zero]
    rw [hsum_zero, zero_smul]
  have hsum_erase :
      ∑ i : Fin (Nat.card (ConjClasses G)),
          (irrepDegree G i : ℝ) * hsNormSq (groupFourierTransform f (unitaryIrrep G i)) =
        ∑ i ∈ Finset.univ.erase (trivialIrrepIdx G),
          (irrepDegree G i : ℝ) *
            hsNormSq (pmfFourierTransform T (unitaryIrrep G i) ^ k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (trivialIrrepIdx G))]
    have h0 : hsNormSq (groupFourierTransform f (unitaryIrrep G (trivialIrrepIdx G))) = 0 :=
      (hsNormSq_eq_zero_iff _).mpr htriv_zero
    rw [h0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ trivialIrrepIdx G := (Finset.mem_erase.mp hi).1
    have hdiff :
        groupFourierTransform f (unitaryIrrep G i) =
          pmfFourierTransform (convPow T k) (unitaryIrrep G i) -
            pmfFourierTransform (PMF.uniformOfFintype G) (unitaryIrrep G i) := by
      unfold pmfFourierTransform groupFourierTransform
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [f, Complex.ofReal_sub, sub_smul]
    rw [hdiff, pmfFourierTransform_uniform_eq_zero hne, sub_zero, pmfFourierTransform_convPow]
  rwa [hsum_erase] at hcs

/-! ### Disproof of Misattributed Equation (2) (`eq:fourier-decay`, `main.tex:353`) -/

/-- Integral matrix model of the 2-dimensional standard representation of `S₃`. -/
private def stdRepS3Int : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun σ :=
    !![((if σ 0 = 0 then (1 : ℤ) else 0) - if σ 1 = 0 then 1 else 0),
       ((if σ 1 = 0 then (1 : ℤ) else 0) - if σ 2 = 0 then 1 else 0);
       ((if σ 1 = 2 then (1 : ℤ) else 0) - if σ 0 = 2 then 1 else 0),
       ((if σ 2 = 2 then (1 : ℤ) else 0) - if σ 1 = 2 then 1 else 0)]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' σ τ := by
    ext i j; fin_cases σ <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;> decide

/-- Explicit 2-dimensional standard representation of `S₃ = Equiv.Perm (Fin 3)` acting on the
zero-sum plane `{(x₀, x₁, x₂) : x₀ + x₁ + x₂ = 0}` in basis `v₀ = (1, -1, 0), v₁ = (0, 1, -1)`. -/
def stdRepS3 : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ :=
  ((Int.castRingHom ℂ).mapMatrix.toMonoidHom).comp stdRepS3Int

private lemma stdRepS3_trace_eq (σ : Equiv.Perm (Fin 3)) :
    Matrix.trace (stdRepS3 σ) = ((Matrix.trace (stdRepS3Int σ) : ℤ) : ℂ) := by
  simp [stdRepS3, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The character of `stdRepS3` at the transposition `swap 0 1` is `0`, and `dim = 2`. -/
theorem stdRepS3_trace_swap :
    Matrix.trace (stdRepS3 (Equiv.swap (0 : Fin 3) 1)) = 0 := by
  rw [stdRepS3_trace_eq]
  have h : Matrix.trace (stdRepS3Int (Equiv.swap (0 : Fin 3) 1)) = 0 := by decide
  simp [h]

/-- The squared character norm of `stdRepS3` sums to `|S₃| = 6`, certifying irreducibility. -/
theorem stdRepS3_irreducible_char_sq :
    ∑ σ : Equiv.Perm (Fin 3), ‖Matrix.trace (stdRepS3 σ)‖ ^ 2 = 6 := by
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      ‖Matrix.trace (stdRepS3 σ)‖ ^ 2 = ((Matrix.trace (stdRepS3Int σ) ^ 2 : ℤ) : ℝ) := by
    intro σ
    rw [stdRepS3_trace_eq, Complex.norm_intCast, sq_abs]
    push_cast
    rfl
  simp_rw [hterm, ← Int.cast_sum]
  have hsum : (∑ σ : Equiv.Perm (Fin 3), Matrix.trace (stdRepS3Int σ) ^ 2) = 6 := by decide
  rw [hsum]
  norm_num

/-- **Disproof of Equation (2) (`eq:fourier-decay`, `main.tex:353`)**:
For the top-to-random shuffle $T$ on $S_3$ at the 2-dimensional standard irreducible representation
`stdRepS3`, the Fourier matrix $\hat{T}(\mathrm{std})$ has trace $1/3$, whereas the claimed
formula $\bigl(\frac{1}{n} + \frac{n-1}{n} \frac{\chi(\tau)}{d}\bigr) I_d$ (valid for random
transpositions, not top-to-random) has trace $2/3$; hence $\hat{T}(\mathrm{std})$ cannot equal
(nor even be conjugate to) that scalar matrix. -/
theorem topToRandom_fourier_eq_refuted :
    let T := topToRandomPMF 3
    let r : ℂ := Matrix.trace (stdRepS3 (Equiv.swap (0 : Fin 3) 1)) / 2
    Matrix.trace (pmfFourierTransform T stdRepS3) = (1 / 3 : ℂ) ∧
      Matrix.trace (((1 / 3 : ℂ) + (2 / 3 : ℂ) * r) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (2 / 3 : ℂ) ∧
      pmfFourierTransform T stdRepS3 ≠
        ((1 / 3 : ℂ) + (2 / 3 : ℂ) * r) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have htr : Matrix.trace (pmfFourierTransform (topToRandomPMF 3) stdRepS3) = (1 / 3 : ℂ) := by
    unfold pmfFourierTransform groupFourierTransform
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul]
    have hstep0 : topToRandomStep 3 0 = 1 := by
      ext i
      fin_cases i
      · exact congrArg Fin.val (topToRandomStep_apply_self (0 : Fin 3))
      · exact congrArg Fin.val (topToRandomStep_apply_gt (0 : Fin 3) 1 (by decide))
      · exact congrArg Fin.val (topToRandomStep_apply_gt (0 : Fin 3) 2 (by decide))
    have hstep1 : topToRandomStep 3 1 = Equiv.swap (0 : Fin 3) 1 := by
      ext i
      fin_cases i
      · exact (topToRandomStep_apply_lt (1 : Fin 3) 0 (by decide)).trans (by decide)
      · exact (congrArg Fin.val (topToRandomStep_apply_self (1 : Fin 3))).trans (by decide)
      · exact (congrArg Fin.val (topToRandomStep_apply_gt (1 : Fin 3) 2 (by decide))).trans
          (by decide)
    have hstep2 : topToRandomStep 3 2 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
      ext i
      fin_cases i
      · exact (topToRandomStep_apply_lt (2 : Fin 3) 0 (by decide)).trans (by decide)
      · exact (topToRandomStep_apply_lt (2 : Fin 3) 1 (by decide)).trans (by decide)
      · exact (congrArg Fin.val (topToRandomStep_apply_self (2 : Fin 3))).trans (by decide)
    have hsupp : ∀ σ : Equiv.Perm (Fin 3),
        ((topToRandomPMF 3 σ).toReal : ℂ) =
          if σ = topToRandomStep 3 0 ∨ σ = topToRandomStep 3 1 ∨ σ = topToRandomStep 3 2
          then (3 : ℂ)⁻¹ else 0 := by
      intro σ
      by_cases h0 : σ = topToRandomStep 3 0
      · subst h0; simp [topToRandomPMF_apply_step]
      by_cases h1 : σ = topToRandomStep 3 1
      · subst h1; simp [topToRandomPMF_apply_step]
      by_cases h2 : σ = topToRandomStep 3 2
      · subst h2; simp [topToRandomPMF_apply_step]
      have hnone : ∀ j : Fin 3, topToRandomStep 3 j ≠ σ := by
        intro j
        fin_cases j
        · exact Ne.symm h0
        · exact Ne.symm h1
        · exact Ne.symm h2
      rw [topToRandomPMF_apply_of_not_mem 3 σ hnone]
      simp [h0, h1, h2]
    simp_rw [hsupp]
    have hsum : ∑ σ : Equiv.Perm (Fin 3),
        (if σ = topToRandomStep 3 0 ∨ σ = topToRandomStep 3 1 ∨ σ = topToRandomStep 3 2
          then (3 : ℂ)⁻¹ else 0) * Matrix.trace (stdRepS3 σ) =
        (3 : ℂ)⁻¹ * (Matrix.trace (stdRepS3 (topToRandomStep 3 0)) +
          Matrix.trace (stdRepS3 (topToRandomStep 3 1)) +
          Matrix.trace (stdRepS3 (topToRandomStep 3 2))) := by
      have h01 : topToRandomStep 3 0 ≠ topToRandomStep 3 1 :=
        fun h => by have := topToRandomStep_injective 3 h; simp at this
      have h02 : topToRandomStep 3 0 ≠ topToRandomStep 3 2 :=
        fun h => by have := topToRandomStep_injective 3 h; simp at this
      have h12 : topToRandomStep 3 1 ≠ topToRandomStep 3 2 :=
        fun h => by have := topToRandomStep_injective 3 h; simp at this
      have hfilt :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
            σ = topToRandomStep 3 0 ∨ σ = topToRandomStep 3 1 ∨ σ = topToRandomStep 3 2) =
          {topToRandomStep 3 0, topToRandomStep 3 1, topToRandomStep 3 2} := by
        ext σ; simp
      have hite : ∀ σ : Equiv.Perm (Fin 3),
          (if σ = topToRandomStep 3 0 ∨ σ = topToRandomStep 3 1 ∨ σ = topToRandomStep 3 2
            then (3 : ℂ)⁻¹ else 0) * Matrix.trace (stdRepS3 σ) =
          if σ = topToRandomStep 3 0 ∨ σ = topToRandomStep 3 1 ∨ σ = topToRandomStep 3 2
            then (3 : ℂ)⁻¹ * Matrix.trace (stdRepS3 σ) else 0 := by
        intro σ; split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter, hfilt, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      ring
    rw [hsum]
    have ht0 : Matrix.trace (stdRepS3 (topToRandomStep 3 0)) = 2 := by
      rw [hstep0, map_one]; simp [Matrix.trace, Matrix.diag]
    have ht1 : Matrix.trace (stdRepS3 (topToRandomStep 3 1)) = 0 := by
      rw [hstep1, stdRepS3_trace_swap]
    have ht2 : Matrix.trace (stdRepS3 (topToRandomStep 3 2)) = -1 := by
      rw [hstep2, stdRepS3_trace_eq]
      have h : Matrix.trace (stdRepS3Int (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) = -1 := by
        decide
      rw [h]
      norm_num
    rw [ht0, ht1, ht2]
    ring
  have hr : Matrix.trace (stdRepS3 (Equiv.swap (0 : Fin 3) 1)) / 2 = 0 := by
    rw [stdRepS3_trace_swap, zero_div]
  have hrhs :
      Matrix.trace (((1 / 3 : ℂ) + (2 / 3 : ℂ) *
          (Matrix.trace (stdRepS3 (Equiv.swap (0 : Fin 3) 1)) / 2)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (2 / 3 : ℂ) := by
    rw [hr]
    simp [Matrix.trace, Matrix.diag]
    ring
  refine ⟨htr, hrhs, fun heq => ?_⟩
  have := congrArg Matrix.trace heq
  rw [htr, hrhs] at this
  norm_num at this

end Papers.arxiv_2606_13034
