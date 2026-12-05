module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi,
"Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system",
arXiv:2606.25113 (2026-06-23), https://arxiv.org/abs/2606.25113.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lie Symmetry Algebra and Adjoint Representation for the 2D FLKS System

Formalization of the 4-dimensional Lie point symmetry algebra `ℝ ⊕ e(2)` admitted by the
`(2+1)`-dimensional flux-limited Keller--Segel (FLKS) system, its commutation relations, its
exponential adjoint representation `Ad(exp (ε Xᵢ)) = NormedSpace.exp (-ad (ε Xᵢ))`, and the
explicit adjoint matrices `A₂(ε), A₃(ε), A₄(ε)`.

## Main declarations

* `Papers.arxiv_2606_25113.FlksSymmAlg`: canonical 4-dimensional real Lie algebra `ℝ ⊕ e(2)`
  with generators `gen1` (`∂_t`), `gen2` (`∂_x`), `gen3` (`∂_y`), `gen4` (`y ∂_x - x ∂_y`),
  equipped with `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, `LieRing`, and
  `LieAlgebra ℝ`.
* `Papers.arxiv_2606_25113.finrank_flksSymmAlg`, `Papers.arxiv_2606_25113.gen1_mem_center`:
  dimension 4 and centrality of `X₁`.
* `Papers.arxiv_2606_25113.adCLM`, `Papers.arxiv_2606_25113.adExp`: continuous adjoint
  endomorphism and exponential adjoint Lie automorphism `FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg`.
* `Papers.arxiv_2606_25113.adjMat2`, `Papers.arxiv_2606_25113.adjMat3`,
  `Papers.arxiv_2606_25113.adjMat4`: adjoint matrices `A₂, A₃, A₄` matched against
  `adExp (-ε • genᵢ)`.

## Source correspondence

* Source: `Lie_symmetry_analysis_of_a__2+1_-dimensional_flux-limited.tex`
  (`arXiv:2606.25113 (2026-06-23)`), Section 2.1–2.2 (, lines 257--303)
  and Section 3.1 (lines 311--382).

## Formalization Notes

None (note on sign/matrix convention: the source matrices `A₂(ε), A₃(ε), A₄(ε)` act on column
coordinate vectors as `adExp (-ε • Xᵢ)`).
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open scoped Matrix Nat

/-- The 4-dimensional Lie symmetry algebra `ℝ ⊕ e(2)` of the `(2+1)`-dimensional FLKS system,
represented by its coordinates in the basis `(X₁, X₂, X₃, X₄) = (∂_t, ∂_x, ∂_y, y∂_x - x∂_y)`. -/
@[ext]
structure FlksSymmAlg where
  /-- Coordinate vector in the canonical basis `(X₁, X₂, X₃, X₄)`. -/
  coords : Fin 4 → ℝ

namespace FlksSymmAlg

/-- Zero element of `FlksSymmAlg`. -/
instance : Zero FlksSymmAlg := ⟨⟨0⟩⟩
/-- Coordinatewise addition on `FlksSymmAlg`. -/
instance : Add FlksSymmAlg := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
/-- Coordinatewise negation on `FlksSymmAlg`. -/
instance : Neg FlksSymmAlg := ⟨fun u ↦ ⟨-u.coords⟩⟩
/-- Coordinatewise subtraction on `FlksSymmAlg`. -/
instance : Sub FlksSymmAlg := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
/-- Real scalar multiplication on `FlksSymmAlg`. -/
instance : SMul ℝ FlksSymmAlg := ⟨fun r u ↦ ⟨r • u.coords⟩⟩

@[simp] theorem zero_coords : (0 : FlksSymmAlg).coords = 0 := rfl
@[simp] theorem add_coords (u v : FlksSymmAlg) : (u + v).coords = u.coords + v.coords := rfl
@[simp] theorem neg_coords (u : FlksSymmAlg) : (-u).coords = -u.coords := rfl
@[simp] theorem sub_coords (u v : FlksSymmAlg) : (u - v).coords = u.coords - v.coords := rfl
@[simp] theorem smul_coords (r : ℝ) (u : FlksSymmAlg) : (r • u).coords = r • u.coords := rfl

/-- Additive commutative group structure on `FlksSymmAlg`. -/
instance : AddCommGroup FlksSymmAlg where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

/-- Real vector space structure on `FlksSymmAlg`. -/
instance : Module ℝ FlksSymmAlg where
  one_smul a := by ext i; simp
  mul_smul r s a := by
    ext i; change (r * s) * a.coords i = r * (s * a.coords i); ring
  smul_zero r := by ext i; simp
  smul_add r a b := by
    ext i; change r * (a.coords i + b.coords i) = r * a.coords i + r * b.coords i; ring
  add_smul r s a := by
    ext i; change (r + s) * a.coords i = r * a.coords i + s * a.coords i; ring
  zero_smul a := by ext i; simp

/-- Canonical linear equivalence between `FlksSymmAlg` and `Fin 4 → ℝ`. -/
def coordsLinearEquiv : FlksSymmAlg ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordsLinearEquiv_apply (u : FlksSymmAlg) : coordsLinearEquiv u = u.coords := rfl

@[simp]
theorem coordsLinearEquiv_symm_apply (v : Fin 4 → ℝ) : coordsLinearEquiv.symm v = ⟨v⟩ := rfl

@[simp]
theorem sum_coords {ι : Type*} (s : Finset ι) (f : ι → FlksSymmAlg) :
    (∑ i ∈ s, f i).coords = ∑ i ∈ s, (f i).coords :=
  map_sum coordsLinearEquiv.toLinearMap f s

@[simp]
theorem nsmul_coords (n : ℕ) (u : FlksSymmAlg) : (n • u).coords = n • u.coords :=
  map_nsmul coordsLinearEquiv.toLinearMap n u

/-- Normed group structure induced from `Fin 4 → ℝ`. -/
noncomputable instance : NormedAddCommGroup FlksSymmAlg :=
  NormedAddCommGroup.induced FlksSymmAlg (Fin 4 → ℝ)
    coordsLinearEquiv.toAddEquiv (AddEquiv.injective _)

/-- Real normed space structure induced from `Fin 4 → ℝ`. -/
noncomputable instance : NormedSpace ℝ FlksSymmAlg :=
  NormedSpace.induced ℝ FlksSymmAlg (Fin 4 → ℝ) coordsLinearEquiv

private noncomputable def coordsUniformEquiv : FlksSymmAlg ≃ᵤ (Fin 4 → ℝ) where
  toEquiv := coordsLinearEquiv.toEquiv
  uniformContinuous_toFun := uniformContinuous_iff_le_comap.mpr le_rfl
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- Completeness of `FlksSymmAlg` inherited from `Fin 4 → ℝ`. -/
instance : CompleteSpace FlksSymmAlg :=
  completeSpace_congr coordsUniformEquiv.isUniformEmbedding |>.mpr inferInstance

/-- Finite-dimensionality of `FlksSymmAlg` over `ℝ`. -/
instance : FiniteDimensional ℝ FlksSymmAlg :=
  coordsLinearEquiv.symm.finiteDimensional

/-- Lie bracket on `FlksSymmAlg`, encoding `[X₂, X₄] = -X₃` and `[X₃, X₄] = X₂`. -/
instance : Bracket FlksSymmAlg FlksSymmAlg where
  bracket u v :=
    ⟨![0, u.coords 2 * v.coords 3 - u.coords 3 * v.coords 2,
      u.coords 3 * v.coords 1 - u.coords 1 * v.coords 3, 0]⟩

/-- Defining formula for the Lie bracket on `FlksSymmAlg`. -/
theorem bracket_def (u v : FlksSymmAlg) :
    ⁅u, v⁆ =
      ⟨![0, u.coords 2 * v.coords 3 - u.coords 3 * v.coords 2,
        u.coords 3 * v.coords 1 - u.coords 1 * v.coords 3, 0]⟩ :=
  rfl

@[simp] theorem bracket_coords_zero (u v : FlksSymmAlg) : ⁅u, v⁆.coords 0 = 0 := rfl

@[simp]
theorem bracket_coords_one (u v : FlksSymmAlg) :
    ⁅u, v⁆.coords 1 = u.coords 2 * v.coords 3 - u.coords 3 * v.coords 2 := rfl

@[simp]
theorem bracket_coords_two (u v : FlksSymmAlg) :
    ⁅u, v⁆.coords 2 = u.coords 3 * v.coords 1 - u.coords 1 * v.coords 3 := rfl

@[simp] theorem bracket_coords_three (u v : FlksSymmAlg) : ⁅u, v⁆.coords 3 = 0 := rfl

/-- Lie ring structure on `FlksSymmAlg`. -/
instance : LieRing FlksSymmAlg where
  add_lie u v w := by ext i; fin_cases i <;> simp <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp <;> ring
  lie_self u := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp <;> ring

/-- Real Lie algebra structure on `FlksSymmAlg`. -/
instance : LieAlgebra ℝ FlksSymmAlg where
  lie_smul r u v := by ext i; fin_cases i <;> simp <;> ring

end FlksSymmAlg

/-- Time translation symmetry generator `X₁ = ∂_t`. -/
def gen1 : FlksSymmAlg := ⟨![1, 0, 0, 0]⟩

/-- Spatial translation symmetry generator `X₂ = ∂_x`. -/
def gen2 : FlksSymmAlg := ⟨![0, 1, 0, 0]⟩

/-- Spatial translation symmetry generator `X₃ = ∂_y`. -/
def gen3 : FlksSymmAlg := ⟨![0, 0, 1, 0]⟩

/-- Planar rotation symmetry generator `X₄ = y ∂_x - x ∂_y`. -/
def gen4 : FlksSymmAlg := ⟨![0, 0, 0, 1]⟩

@[simp] theorem gen1_coords : gen1.coords = ![1, 0, 0, 0] := rfl
@[simp] theorem gen2_coords : gen2.coords = ![0, 1, 0, 0] := rfl
@[simp] theorem gen3_coords : gen3.coords = ![0, 0, 1, 0] := rfl
@[simp] theorem gen4_coords : gen4.coords = ![0, 0, 0, 1] := rfl

/-- Coordinate expansion of any element in terms of the four basis generators. -/
theorem eq_sum_gens (Z : FlksSymmAlg) :
    Z = Z.coords 0 • gen1 + Z.coords 1 • gen2 + Z.coords 2 • gen3 + Z.coords 3 • gen4 := by
  ext i
  fin_cases i <;> simp

/-- The FLKS Lie symmetry algebra has dimension 4 over `ℝ`. -/
theorem finrank_flksSymmAlg : Module.finrank ℝ FlksSymmAlg = 4 := by
  rw [FlksSymmAlg.coordsLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Nonzero commutator `[X₂, X₄] = -X₃`. -/
@[simp] theorem bracket_gen2_gen4 : ⁅gen2, gen4⁆ = -gen3 := by
  ext i; fin_cases i <;> simp

/-- Nonzero commutator `[X₃, X₄] = X₂`. -/
@[simp] theorem bracket_gen3_gen4 : ⁅gen3, gen4⁆ = gen2 := by
  ext i; fin_cases i <;> simp

/-- Skew-symmetric commutator `[X₄, X₂] = X₃`. -/
@[simp] theorem bracket_gen4_gen2 : ⁅gen4, gen2⁆ = gen3 := by
  ext i; fin_cases i <;> simp

/-- Skew-symmetric commutator `[X₄, X₃] = -X₂`. -/
@[simp] theorem bracket_gen4_gen3 : ⁅gen4, gen3⁆ = -gen2 := by
  ext i; fin_cases i <;> simp

/-- Zero commutators involving `X₁` on the left. -/
@[simp] theorem bracket_gen1_left (Z : FlksSymmAlg) : ⁅gen1, Z⁆ = 0 := by
  ext i; fin_cases i <;> simp

/-- Zero commutators involving `X₁` on the right. -/
@[simp] theorem bracket_gen1_right (Z : FlksSymmAlg) : ⁅Z, gen1⁆ = 0 := by
  ext i; fin_cases i <;> simp

/-- Zero commutator `[X₂, X₃] = 0`. -/
@[simp] theorem bracket_gen2_gen3 : ⁅gen2, gen3⁆ = 0 := by
  ext i; fin_cases i <;> simp

/-- Zero commutator `[X₃, X₂] = 0`. -/
@[simp] theorem bracket_gen3_gen2 : ⁅gen3, gen2⁆ = 0 := by
  ext i; fin_cases i <;> simp

/-- The time-translation generator `X₁` belongs to the center of `FlksSymmAlg`. -/
theorem gen1_mem_center : gen1 ∈ LieAlgebra.center ℝ FlksSymmAlg :=
  fun Z ↦ bracket_gen1_right Z

/-! ### Automorphism Group Structure & Exponential Adjoint Representation -/

/-- Group structure on Lie algebra automorphisms of `FlksSymmAlg` via composition. -/
instance : Group (FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg) where
  mul e₁ e₂ := e₂.trans e₁
  one := LieEquiv.refl
  inv e := e.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel e := LieEquiv.ext fun x ↦ e.symm_apply_apply x

@[simp]
theorem lieEquiv_mul_apply (e₁ e₂ : FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg) (Z : FlksSymmAlg) :
    (e₁ * e₂) Z = e₁ (e₂ Z) := rfl

@[simp]
theorem lieEquiv_inv_apply (e : FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg) (Z : FlksSymmAlg) :
    e⁻¹ Z = e.symm Z := rfl

@[simp]
theorem lieEquiv_one_apply (Z : FlksSymmAlg) :
    (1 : FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg) Z = Z := rfl

/-- The adjoint action `ad Y = ⁅Y, ·⁆` as a continuous linear endomorphism on `FlksSymmAlg`. -/
noncomputable def adCLM (Y : FlksSymmAlg) : FlksSymmAlg →L[ℝ] FlksSymmAlg :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ FlksSymmAlg Y : FlksSymmAlg →ₗ[ℝ] FlksSymmAlg)

@[simp] theorem adCLM_apply (Y Z : FlksSymmAlg) : adCLM Y Z = ⁅Y, Z⁆ := rfl

@[simp] theorem adCLM_add (Y₁ Y₂ : FlksSymmAlg) : adCLM (Y₁ + Y₂) = adCLM Y₁ + adCLM Y₂ := by
  ext Z i; simp [add_lie]

@[simp] theorem adCLM_neg (Y : FlksSymmAlg) : adCLM (-Y) = -adCLM Y := by
  ext Z i; simp

@[simp] theorem adCLM_smul (r : ℝ) (Y : FlksSymmAlg) : adCLM (r • Y) = r • adCLM Y := by
  ext Z i; simp

private noncomputable def coordCLM (i : Fin 4) : FlksSymmAlg →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp FlksSymmAlg.coordsLinearEquiv.toLinearMap)

private lemma coordCLM_apply (i : Fin 4) (Z : FlksSymmAlg) : coordCLM i Z = Z.coords i := rfl

private lemma exp_pow_apply_hasSum (T : FlksSymmAlg →L[ℝ] FlksSymmAlg) (Z : FlksSymmAlg) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (T ^ n) Z) (NormedSpace.exp T Z) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have h2 := h1.map (ContinuousLinearMap.apply ℝ FlksSymmAlg Z)
    (ContinuousLinearMap.apply ℝ FlksSymmAlg Z).continuous
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply] using h2

private lemma exp_pow_coord_hasSum (T : FlksSymmAlg →L[ℝ] FlksSymmAlg) (Z : FlksSymmAlg)
    (i : Fin 4) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) * ((T ^ n) Z).coords i)
      ((NormedSpace.exp T Z).coords i) := by
  have h := (exp_pow_apply_hasSum T Z).map (coordCLM i) (coordCLM i).continuous
  simpa only [Function.comp_def, coordCLM_apply, FlksSymmAlg.smul_coords, Pi.smul_apply,
    smul_eq_mul] using h

private lemma neg_adCLM_pow_lie (Y u v : FlksSymmAlg) (n : ℕ) :
    ((-adCLM Y) ^ n) ⁅u, v⁆ =
      ∑ ij ∈ Finset.antidiagonal n,
        n.choose ij.1 • ⁅((-adCLM Y) ^ ij.1) u, ((-adCLM Y) ^ ij.2) v⁆ := by
  have hder : ∀ a b : FlksSymmAlg,
      (-adCLM Y) ⁅a, b⁆ = ⁅(-adCLM Y) a, b⁆ + ⁅a, (-adCLM Y) b⁆ := by
    intro a b
    simp only [neg_apply, adCLM_apply]
    rw [leibniz_lie Y a b, neg_add, neg_lie, lie_neg]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ ⁅((-adCLM Y) ^ i) u, ((-adCLM Y) ^ j) v⁆) n]
    simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_nsmul,
      hder, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm, add_left_cancel_iff, Finset.sum_congr rfl]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]

private lemma choose_inv_factorial_eq {k l n : ℕ} (hkl : k + l = n) :
    (k !⁻¹ : ℝ) * (l !⁻¹ : ℝ) = (n !⁻¹ : ℝ) * (n.choose k : ℝ) := by
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hl : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hle : k ≤ n := hkl ▸ Nat.le_add_right k l
  have hsub : n - k = l := by omega
  have hc : (n.choose k : ℝ) * k ! * l ! = n ! := by
    rw [← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  field_simp
  linarith

private lemma real_cauchy_sub_eq {a b c d e : ℕ → ℝ} {A B C D' E : ℝ}
    (ha : HasSum a A) (hb : HasSum b B) (hc : HasSum c C) (hd : HasSum d D')
    (he : HasSum e E)
    (hmatch : ∀ n, e n = ∑ kl ∈ Finset.antidiagonal n, (a kl.1 * b kl.2 - c kl.1 * d kl.2)) :
    E = A * B - C * D' := by
  have hab : A * B = ∑' n, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
    rw [← ha.tsum_eq, ← hb.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      ha.summable.norm hb.summable.norm
  have hcd : C * D' = ∑' n, ∑ kl ∈ Finset.antidiagonal n, c kl.1 * d kl.2 := by
    rw [← hc.tsum_eq, ← hd.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hc.summable.norm hd.summable.norm
  have hs1 : Summable fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' ha.summable.norm ha.summable
      hb.summable.norm hb.summable
  have hs2 : Summable fun n ↦ ∑ kl ∈ Finset.antidiagonal n, c kl.1 * d kl.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hc.summable.norm hc.summable
      hd.summable.norm hd.summable
  rw [← he.tsum_eq, hab, hcd, ← hs1.tsum_sub hs2]
  refine tsum_congr fun n ↦ ?_
  rw [hmatch n, Finset.sum_sub_distrib]

private lemma exp_neg_adCLM_coord_zero_three (Y u v : FlksSymmAlg)
    {i : Fin 4} (hi : ∀ W : FlksSymmAlg, ⁅u, v⁆.coords i = 0 →
      ((-adCLM Y) W).coords i = 0) (hi0 : ⁅u, v⁆.coords i = 0) :
    (NormedSpace.exp (-adCLM Y) ⁅u, v⁆).coords i = 0 := by
  have h := (exp_pow_coord_hasSum (-adCLM Y) ⁅u, v⁆ i).tsum_eq.symm
  have hterm : ∀ n : ℕ, ((n ! : ℝ)⁻¹) * (((-adCLM Y) ^ n) ⁅u, v⁆).coords i = 0 := by
    intro n
    cases n with
    | zero => simp [hi0]
    | succ k => rw [pow_succ', mul_apply_eq_comp, hi _ hi0, mul_zero]
  simp [h, hterm]

private lemma antidiagonal_choose_inv_eq {n : ℕ} (kl : ℕ × ℕ)
    (hkl : kl ∈ Finset.antidiagonal n) (a₁ b₁ c₁ d₁ : ℝ) :
    (n ! : ℝ)⁻¹ * ((n.choose kl.1 : ℝ) * (a₁ * b₁ - c₁ * d₁)) =
      ((kl.1 ! : ℝ)⁻¹ * a₁) * ((kl.2 ! : ℝ)⁻¹ * b₁) -
        ((kl.1 ! : ℝ)⁻¹ * c₁) * ((kl.2 ! : ℝ)⁻¹ * d₁) := by
  have hc := choose_inv_factorial_eq (Finset.mem_antidiagonal.mp hkl)
  calc
    (n ! : ℝ)⁻¹ * ((n.choose kl.1 : ℝ) * (a₁ * b₁ - c₁ * d₁))
      = ((n ! : ℝ)⁻¹ * (n.choose kl.1 : ℝ)) * (a₁ * b₁ - c₁ * d₁) := by ring
    _ = ((kl.1 ! : ℝ)⁻¹ * (kl.2 ! : ℝ)⁻¹) * (a₁ * b₁ - c₁ * d₁) := by rw [← hc]
    _ = ((kl.1 ! : ℝ)⁻¹ * a₁) * ((kl.2 ! : ℝ)⁻¹ * b₁) -
          ((kl.1 ! : ℝ)⁻¹ * c₁) * ((kl.2 ! : ℝ)⁻¹ * d₁) := by ring

private lemma exp_neg_adCLM_map_lie (Y u v : FlksSymmAlg) :
    NormedSpace.exp (-adCLM Y) ⁅u, v⁆ =
      ⁅NormedSpace.exp (-adCLM Y) u, NormedSpace.exp (-adCLM Y) v⁆ := by
  let D := -adCLM Y
  have hU (i : Fin 4) := exp_pow_coord_hasSum D u i
  have hV (i : Fin 4) := exp_pow_coord_hasSum D v i
  ext i
  fin_cases i
  · exact exp_neg_adCLM_coord_zero_three Y u v (fun W _ ↦ by simp) rfl
  · refine real_cauchy_sub_eq (hU 2) (hV 3) (hU 3) (hV 2) (exp_pow_coord_hasSum D ⁅u, v⁆ 1) ?_
    intro n
    rw [neg_adCLM_pow_lie Y u v n]
    simp only [FlksSymmAlg.sum_coords, FlksSymmAlg.nsmul_coords, Finset.sum_apply, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun kl hkl ↦ antidiagonal_choose_inv_eq kl hkl _ _ _ _
  · refine real_cauchy_sub_eq (hU 3) (hV 1) (hU 1) (hV 3) (exp_pow_coord_hasSum D ⁅u, v⁆ 2) ?_
    intro n
    rw [neg_adCLM_pow_lie Y u v n]
    simp only [FlksSymmAlg.sum_coords, FlksSymmAlg.nsmul_coords, Finset.sum_apply, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun kl hkl ↦ antidiagonal_choose_inv_eq kl hkl _ _ _ _
  · exact exp_neg_adCLM_coord_zero_three Y u v (fun W _ ↦ by simp) rfl

private lemma exp_neg_adCLM_comp_neg (Y : FlksSymmAlg) :
    NormedSpace.exp (-adCLM Y) * NormedSpace.exp (-adCLM (-Y)) = 1 := by
  have hcomm : Commute (-adCLM Y) (-adCLM (-Y)) := by
    rw [adCLM_neg, neg_neg]
    exact (Commute.refl (adCLM Y)).neg_left
  have hmem : ∀ T : FlksSymmAlg →L[ℝ] FlksSymmAlg,
      T ∈ Metric.eball (0 : FlksSymmAlg →L[ℝ] FlksSymmAlg)
        (NormedSpace.expSeries ℝ (FlksSymmAlg →L[ℝ] FlksSymmAlg)).radius := by
    intro T
    rw [NormedSpace.expSeries_radius_eq_top ℝ (FlksSymmAlg →L[ℝ] FlksSymmAlg)]
    exact edist_lt_top _ _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hmem _) (hmem _),
    adCLM_neg, neg_neg, neg_add_cancel, NormedSpace.exp_zero]

/-- The exponential adjoint automorphism `Ad(exp Y) = NormedSpace.exp (-ad Y)` as a Lie algebra
equivalence on `FlksSymmAlg`. -/
noncomputable def adExp (Y : FlksSymmAlg) : FlksSymmAlg ≃ₗ⁅ℝ⁆ FlksSymmAlg where
  toLinearMap := (NormedSpace.exp (-adCLM Y)).toLinearMap
  map_lie' {u v} := by exact exp_neg_adCLM_map_lie Y u v
  invFun Z := NormedSpace.exp (-adCLM (-Y)) Z
  left_inv Z := by
    have hexp := exp_neg_adCLM_comp_neg (-Y)
    rw [neg_neg] at hexp
    change (NormedSpace.exp (-adCLM (-Y)) * NormedSpace.exp (-adCLM Y)) Z = Z
    rw [hexp]
    rfl
  right_inv Z := by
    change (NormedSpace.exp (-adCLM Y) * NormedSpace.exp (-adCLM (-Y))) Z = Z
    rw [exp_neg_adCLM_comp_neg Y]
    rfl

/-- Unfolding formula for `adExp`. -/
theorem adExp_def (Y Z : FlksSymmAlg) : adExp Y Z = NormedSpace.exp (-adCLM Y) Z := rfl

@[simp]
theorem adExp_symm (Y : FlksSymmAlg) : (adExp Y).symm = adExp (-Y) := by
  ext Z; rfl

@[simp]
theorem adExp_zero : adExp 0 = 1 := by
  ext Z i
  have h0 : adCLM 0 = 0 := by ext W j; simp
  simp [adExp_def, h0]

private lemma adExp_eq_self_of_apply_zero {Y Z : FlksSymmAlg} (h : (-adCLM Y) Z = 0) :
    adExp Y Z = Z := by
  have hTn (n : ℕ) (hn : 1 ≤ n) : ((-adCLM Y) ^ n) Z = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_one, mul_apply_eq_comp, h, map_zero]
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z) Z := by
    have hfin :
        HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z)
          (∑ n ∈ Finset.range 1, (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [hTn n hn]
    simpa using hfin
  rw [adExp_def]
  exact (hsum.unique (exp_pow_apply_hasSum (-adCLM Y) Z)).symm

private lemma adExp_eq_add_of_sq_zero {Y : FlksSymmAlg} (h2 : (-adCLM Y) ^ 2 = 0)
    (Z : FlksSymmAlg) : adExp Y Z = Z + (-adCLM Y) Z := by
  have hTn (n : ℕ) (hn : 2 ≤ n) : (-adCLM Y) ^ n = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, h2, mul_zero]
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z) (Z + (-adCLM Y) Z) := by
    have hfin :
        HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z)
          (∑ n ∈ Finset.range 2, (n !⁻¹ : ℝ) • ((-adCLM Y) ^ n) Z) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [hTn n hn]
    simpa [Finset.sum_range_succ] using hfin
  rw [adExp_def]
  exact (hsum.unique (exp_pow_apply_hasSum (-adCLM Y) Z)).symm

/-- Adjoint action of `X₁ = ∂_t` fixes every element (since `X₁` is central). -/
@[simp]
theorem adExp_smul_gen1 (ε : ℝ) (Z : FlksSymmAlg) : adExp (ε • gen1) Z = Z :=
  adExp_eq_self_of_apply_zero (by simp)

/-- Closed-form adjoint action of `ε X₂` on any element `Z`. -/
theorem adExp_smul_gen2_apply (ε : ℝ) (Z : FlksSymmAlg) :
    adExp (ε • gen2) Z = Z + ⟨![0, 0, ε * Z.coords 3, 0]⟩ := by
  have hT (W : FlksSymmAlg) : (-adCLM (ε • gen2)) W = ⟨![0, 0, ε * W.coords 3, 0]⟩ := by
    ext i; fin_cases i <;> simp
  have hT2 : (-adCLM (ε • gen2)) ^ 2 = 0 := by
    ext W i
    simp only [pow_two, mul_apply_eq_comp, zero_apply, FlksSymmAlg.zero_coords, Pi.zero_apply, hT]
    fin_cases i <;> simp
  rw [adExp_eq_add_of_sq_zero hT2 Z, hT]

/-- Closed-form adjoint action of `ε X₃` on any element `Z`. -/
theorem adExp_smul_gen3_apply (ε : ℝ) (Z : FlksSymmAlg) :
    adExp (ε • gen3) Z = Z + ⟨![0, -(ε * Z.coords 3), 0, 0]⟩ := by
  have hT (W : FlksSymmAlg) : (-adCLM (ε • gen3)) W = ⟨![0, -(ε * W.coords 3), 0, 0]⟩ := by
    ext i; fin_cases i <;> simp
  have hT2 : (-adCLM (ε • gen3)) ^ 2 = 0 := by
    ext W i
    simp only [pow_two, mul_apply_eq_comp, zero_apply, FlksSymmAlg.zero_coords, Pi.zero_apply, hT]
    fin_cases i <;> simp
  rw [adExp_eq_add_of_sq_zero hT2 Z, hT]

/-- Closed-form adjoint action of `X₂` on `X₁`. -/
@[simp] theorem adExp_smul_gen2_gen1 (ε : ℝ) : adExp (ε • gen2) gen1 = gen1 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen2_apply]

/-- Closed-form adjoint action of `X₂` on `X₂`. -/
@[simp] theorem adExp_smul_gen2_gen2 (ε : ℝ) : adExp (ε • gen2) gen2 = gen2 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen2_apply]

/-- Closed-form adjoint action of `X₂` on `X₃`. -/
@[simp] theorem adExp_smul_gen2_gen3 (ε : ℝ) : adExp (ε • gen2) gen3 = gen3 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen2_apply]

/-- Closed-form adjoint action of `X₂` on `X₄`: `Ad(exp (ε X₂)) X₄ = X₄ + ε X₃`. -/
@[simp] theorem adExp_smul_gen2_gen4 (ε : ℝ) : adExp (ε • gen2) gen4 = gen4 + ε • gen3 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen2_apply]

/-- Closed-form adjoint action of `X₃` on `X₁`. -/
@[simp] theorem adExp_smul_gen3_gen1 (ε : ℝ) : adExp (ε • gen3) gen1 = gen1 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen3_apply]

/-- Closed-form adjoint action of `X₃` on `X₂`. -/
@[simp] theorem adExp_smul_gen3_gen2 (ε : ℝ) : adExp (ε • gen3) gen2 = gen2 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen3_apply]

/-- Closed-form adjoint action of `X₃` on `X₃`. -/
@[simp] theorem adExp_smul_gen3_gen3 (ε : ℝ) : adExp (ε • gen3) gen3 = gen3 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen3_apply]

/-- Closed-form adjoint action of `X₃` on `X₄`: `Ad(exp (ε X₃)) X₄ = X₄ - ε X₂`. -/
@[simp] theorem adExp_smul_gen3_gen4 (ε : ℝ) : adExp (ε • gen3) gen4 = gen4 - ε • gen2 := by
  ext i; fin_cases i <;> simp [adExp_smul_gen3_apply, sub_eq_add_neg]

private lemma neg_adCLM_gen4_gen2 : (-adCLM gen4) gen2 = -gen3 := by simp

private lemma neg_adCLM_gen4_gen3 : (-adCLM gen4) gen3 = gen2 := by simp

private lemma neg_adCLM_gen4_pow_even_gen2 (k : ℕ) :
    ((-adCLM gen4) ^ (2 * k)) gen2 = (-1 : ℝ) ^ k • gen2 ∧
      ((-adCLM gen4) ^ (2 * k)) gen3 = (-1 : ℝ) ^ k • gen3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, pow_succ', pow_succ']
    refine ⟨?_, ?_⟩
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, ih.1, map_smul, neg_adCLM_gen4_gen2,
        map_smul, map_neg, neg_adCLM_gen4_gen3, smul_neg, pow_succ, mul_neg_one, neg_smul]
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, ih.2, map_smul, neg_adCLM_gen4_gen3,
        map_smul, neg_adCLM_gen4_gen2, smul_neg, pow_succ, mul_neg_one, neg_smul]

private lemma neg_adCLM_gen4_pow_odd_gen2 (k : ℕ) :
    ((-adCLM gen4) ^ (2 * k + 1)) gen2 = -((-1 : ℝ) ^ k • gen3) ∧
      ((-adCLM gen4) ^ (2 * k + 1)) gen3 = (-1 : ℝ) ^ k • gen2 := by
  refine ⟨?_, ?_⟩
  · rw [pow_succ', mul_apply_eq_comp, (neg_adCLM_gen4_pow_even_gen2 k).1,
      map_smul, neg_adCLM_gen4_gen2, smul_neg]
  · rw [pow_succ', mul_apply_eq_comp, (neg_adCLM_gen4_pow_even_gen2 k).2,
      map_smul, neg_adCLM_gen4_gen3]

/-- Closed-form adjoint action of `X₄` on `X₁`. -/
@[simp]
theorem adExp_smul_gen4_gen1 (ε : ℝ) : adExp (ε • gen4) gen1 = gen1 :=
  adExp_eq_self_of_apply_zero (by simp)

/-- Closed-form adjoint action of `X₄` on `X₄`. -/
@[simp]
theorem adExp_smul_gen4_gen4 (ε : ℝ) : adExp (ε • gen4) gen4 = gen4 :=
  adExp_eq_self_of_apply_zero (by simp)

/-- Closed-form adjoint action of `X₄` on `X₂`:
`Ad(exp (ε X₄)) X₂ = cos ε • X₂ - sin ε • X₃`. -/
@[simp]
theorem adExp_smul_gen4_gen2 (ε : ℝ) :
    adExp (ε • gen4) gen2 = Real.cos ε • gen2 - Real.sin ε • gen3 := by
  let T := -adCLM (ε • gen4)
  have hT_eq : T = ε • (-adCLM gen4) := by ext W i; simp [T, smul_neg]
  have hpow (n : ℕ) : (T ^ n) gen2 = ε ^ n • (((-adCLM gen4) ^ n) gen2) := by
    rw [hT_eq, smul_pow, smul_apply]
  have heven :
      HasSum (fun k : ℕ ↦ ((2 * k)!⁻¹ : ℝ) • (T ^ (2 * k)) gen2) (Real.cos ε • gen2) := by
    refine ((Real.hasSum_cos ε).smul_const gen2).congr_fun fun k ↦ ?_
    rw [hpow (2 * k), (neg_adCLM_gen4_pow_even_gen2 k).1, smul_smul, smul_smul]
    congr 1; ring
  have hodd :
      HasSum (fun k : ℕ ↦ ((2 * k + 1)!⁻¹ : ℝ) • (T ^ (2 * k + 1)) gen2)
        (-(Real.sin ε • gen3)) := by
    refine (((Real.hasSum_sin ε).smul_const gen3).neg).congr_fun fun k ↦ ?_
    rw [hpow (2 * k + 1), (neg_adCLM_gen4_pow_odd_gen2 k).1, smul_neg, smul_neg,
      smul_smul, smul_smul]
    congr 2; ring
  have htot :
      HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (T ^ n) gen2) (Real.cos ε • gen2 - Real.sin ε • gen3) := by
    rw [sub_eq_add_neg]
    exact HasSum.even_add_odd (f := fun n : ℕ ↦ (n !⁻¹ : ℝ) • (T ^ n) gen2) heven hodd
  rw [adExp_def]
  exact (htot.unique (exp_pow_apply_hasSum T gen2)).symm

/-- Closed-form adjoint action of `X₄` on `X₃`:
`Ad(exp (ε X₄)) X₃ = sin ε • X₂ + cos ε • X₃`. -/
@[simp]
theorem adExp_smul_gen4_gen3 (ε : ℝ) :
    adExp (ε • gen4) gen3 = Real.sin ε • gen2 + Real.cos ε • gen3 := by
  let T := -adCLM (ε • gen4)
  have hT_eq : T = ε • (-adCLM gen4) := by ext W i; simp [T, smul_neg]
  have hpow (n : ℕ) : (T ^ n) gen3 = ε ^ n • (((-adCLM gen4) ^ n) gen3) := by
    rw [hT_eq, smul_pow, smul_apply]
  have heven :
      HasSum (fun k : ℕ ↦ ((2 * k)!⁻¹ : ℝ) • (T ^ (2 * k)) gen3) (Real.cos ε • gen3) := by
    refine ((Real.hasSum_cos ε).smul_const gen3).congr_fun fun k ↦ ?_
    rw [hpow (2 * k), (neg_adCLM_gen4_pow_even_gen2 k).2, smul_smul, smul_smul]
    congr 1; ring
  have hodd :
      HasSum (fun k : ℕ ↦ ((2 * k + 1)!⁻¹ : ℝ) • (T ^ (2 * k + 1)) gen3)
        (Real.sin ε • gen2) := by
    refine ((Real.hasSum_sin ε).smul_const gen2).congr_fun fun k ↦ ?_
    rw [hpow (2 * k + 1), (neg_adCLM_gen4_pow_odd_gen2 k).2, smul_smul, smul_smul]
    congr 1; ring
  have htot :
      HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (T ^ n) gen3) (Real.sin ε • gen2 + Real.cos ε • gen3) := by
    rw [add_comm]
    exact HasSum.even_add_odd (f := fun n : ℕ ↦ (n !⁻¹ : ℝ) • (T ^ n) gen3) heven hodd
  rw [adExp_def]
  exact (htot.unique (exp_pow_apply_hasSum T gen3)).symm

/-- Closed-form adjoint action of `ε X₄` on any element `Z`. -/
theorem adExp_smul_gen4_apply (ε : ℝ) (Z : FlksSymmAlg) :
    adExp (ε • gen4) Z =
      Z.coords 0 • gen1 +
        (Real.cos ε * Z.coords 1 + Real.sin ε * Z.coords 2) • gen2 +
        (-Real.sin ε * Z.coords 1 + Real.cos ε * Z.coords 2) • gen3 +
        Z.coords 3 • gen4 := by
  conv_lhs => rw [eq_sum_gens Z]
  simp only [map_add, map_smul, adExp_smul_gen4_gen1, adExp_smul_gen4_gen2,
    adExp_smul_gen4_gen3, adExp_smul_gen4_gen4]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### Adjoint Matrices `A₂, A₃, A₄` -/

/-- Adjoint representation matrix `A₂(ε)` acting on coordinate vectors as `adExp (-ε • gen2)`. -/
def adjMat2 (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 2 ∧ j = 3 then -ε
    else 0

/-- Adjoint representation matrix `A₃(ε)` acting on coordinate vectors as `adExp (-ε • gen3)`. -/
def adjMat3 (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 1 ∧ j = 3 then ε
    else 0

/-- Adjoint representation matrix `A₄(ε)` acting on coordinate vectors as `adExp (-ε • gen4)`. -/
noncomputable def adjMat4 (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
    else if i = 1 ∧ j = 1 then Real.cos ε
    else if i = 1 ∧ j = 2 then -Real.sin ε
    else if i = 2 ∧ j = 1 then Real.sin ε
    else if i = 2 ∧ j = 2 then Real.cos ε
    else 0

/-- Matrix `A₂(ε)` agrees with `adExp (-ε • gen2)` on coordinate vectors. -/
theorem adjMat2_mulVec (ε : ℝ) (Z : FlksSymmAlg) :
    adjMat2 ε *ᵥ Z.coords = (adExp (-ε • gen2) Z).coords := by
  ext i
  rw [adExp_smul_gen2_apply]
  fin_cases i <;> simp [adjMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Matrix `A₃(ε)` agrees with `adExp (-ε • gen3)` on coordinate vectors. -/
theorem adjMat3_mulVec (ε : ℝ) (Z : FlksSymmAlg) :
    adjMat3 ε *ᵥ Z.coords = (adExp (-ε • gen3) Z).coords := by
  ext i
  rw [adExp_smul_gen3_apply]
  fin_cases i <;> simp [adjMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Matrix `A₄(ε)` agrees with `adExp (-ε • gen4)` on coordinate vectors. -/
theorem adjMat4_mulVec (ε : ℝ) (Z : FlksSymmAlg) :
    adjMat4 ε *ᵥ Z.coords = (adExp (-ε • gen4) Z).coords := by
  ext i
  rw [adExp_smul_gen4_apply]
  fin_cases i <;>
    simp [adjMat4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cos_neg, Real.sin_neg]

end Papers.arxiv_2606_25113
