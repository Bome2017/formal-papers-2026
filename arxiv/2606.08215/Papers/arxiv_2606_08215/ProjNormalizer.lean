module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2606_08215.PauliHeisenberg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Projective Linear Normalizer of the Composite Heisenberg Group

This module establishes power and commutator identities for composite Weyl operators together
with Remark 2.1 of `arXiv:2606.08215v1`: any projective general linear transformation
normalizing $\overline{\mathcal{H}}_d$ belongs to $\overline{\mathrm{U}}(N)$, so
$N_{\overline{\mathrm{GL}}(N, \mathbb{C})}(\overline{\mathcal{H}}_d) =
\overline{\mathcal{C}}_d$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».weylOp_pow`, `Papers.«arxiv-2606.08215».weylOp_pow_two_mul_prod`,
  `Papers.«arxiv-2606.08215».weylOp_basis_pow_card`, `Papers.«arxiv-2606.08215».weylOp_comm`:
  power and commutation formulas for $W(a, b)$.
* `Papers.«arxiv-2606.08215».unitaryToGL`, `Papers.«arxiv-2606.08215».adGL`,
  `Papers.«arxiv-2606.08215».projUnit`, `Papers.«arxiv-2606.08215».projGL`:
  general linear conjugation and projective unitary / general linear groups.
* `Papers.«arxiv-2606.08215».projCliffordGroup_eq_normalizer_projUnit`,
  `Papers.«arxiv-2606.08215».normalizer_projGL_le_projUnit`,
  `Papers.«arxiv-2606.08215».normalizer_projGL_eq_projClifford`: Remark 2.1.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 250–258): Remark 2.1 on
  $N_{\overline{\mathrm{GL}}(N, \mathbb{C})}(\overline{\mathcal{H}}_{(n_1,\dots,n_k)}) =
  \overline{\mathcal{C}}_{(n_1,\dots,n_k)}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Powers and commutators of composite Weyl operators -/

/-- Phase factor $\prod_i \omega_{d_i}^{\binom{m}{2} a_i b_i} \in \mathrm{U}(1)$ arising in
$W(a, b)^m$. -/
noncomputable def weylPowPhase {k : ℕ} (d : Fin k → ℕ) (a b : Fin k → ℤ) (m : ℕ) :
    unitary ℂ :=
  ⟨∏ i, (omega (d i)) ^ ((↑(m * (m - 1) / 2) : ℤ) * (a i * b i)),
    Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩

private lemma tri_succ (m : ℕ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases r with
    | zero => simp
    | succ r =>
      have hsub : r + 1 + (r + 1) - 1 = 2 * r + 1 := by omega
      have h1 : (r + 1 + (r + 1)) * (r + 1 + (r + 1) - 1) =
          2 * ((r + 1) * (2 * r + 1)) := by
        rw [hsub]; ring
      have h2 : (r + 1 + (r + 1) + 1) * (r + 1 + (r + 1)) =
          2 * ((2 * r + 3) * (r + 1)) := by ring
      rw [h1, h2, Nat.mul_div_right _ Nat.zero_lt_two, Nat.mul_div_right _ Nat.zero_lt_two]
      ring
  · have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    have h1 : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by
      rw [hsub]; ring
    have h2 : (2 * r + 1 + 1) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
    rw [h1, h2, Nat.mul_div_right _ Nat.zero_lt_two, Nat.mul_div_right _ Nat.zero_lt_two]
    ring

/-- Central scalar factors distribute over natural powers in $\mathrm{U}(\iota)$. -/
theorem scalarUnit_mul_pow (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ)
    (U : Matrix.unitaryGroup ι ℂ) (m : ℕ) :
    (scalarUnit ι z * U) ^ m = scalarUnit ι (z ^ m) * U ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc (scalarUnit ι (z ^ m)),
      ← mul_assoc (U ^ m), ← scalarUnit_comm ι z (U ^ m), mul_assoc, ← mul_assoc (scalarUnit ι _),
      scalarUnit_mul]

/-- Power formula for composite Weyl operators: $W(a, b)^m = \zeta \, W(ma, mb)$ for a unit
scalar $\zeta \in \mathrm{U}(1)$. -/
theorem weylOp_pow {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) (m : ℕ) :
    (weylOp d a b) ^ m =
      scalarUnit (MultiIdx d) (weylPowPhase d a b m) *
        weylOp d (fun i ↦ (m : ℤ) * a i) (fun i ↦ (m : ℤ) * b i) := by
  induction m with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    have hph : weylPowPhase d a b 0 = 1 := Subtype.ext (by simp [weylPowPhase])
    rw [hph, scalarUnit_one, one_mul]
    exact (weylOp_zero d).symm
  | succ m ih =>
    rw [pow_succ, ih, mul_assoc, weylOp_mul, ← mul_assoc, scalarUnit_mul]
    have hfun1 : (fun i ↦ (m : ℤ) * a i) + a = fun i ↦ ((m + 1 : ℕ) : ℤ) * a i := by
      ext i; simp only [Pi.add_apply]; push_cast; ring
    have hfun2 : (fun i ↦ (m : ℤ) * b i) + b = fun i ↦ ((m + 1 : ℕ) : ℤ) * b i := by
      ext i; simp only [Pi.add_apply]; push_cast; ring
    rw [hfun1, hfun2]
    congr 2
    apply Subtype.ext
    simp only [weylPowPhase, Submonoid.coe_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_add₀ (omega_ne_zero (d i))]
    congr 1
    have htri : ((m * (m - 1) / 2 : ℕ) : ℤ) + (m : ℤ) = (((m + 1) * m / 2 : ℕ) : ℤ) := by
      exact_mod_cast tri_succ m
    calc
      ((m * (m - 1) / 2 : ℕ) : ℤ) * (a i * b i) + a i * ((m : ℤ) * b i)
          = (((m * (m - 1) / 2 : ℕ) : ℤ) + (m : ℤ)) * (a i * b i) := by ring
      _ = (((m + 1) * m / 2 : ℕ) : ℤ) * (a i * b i) := by rw [htri]

/-- Every composite Weyl operator satisfies $W(a, b)^{2 \prod_i d_i} = 1$. -/
theorem weylOp_pow_two_mul_prod {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    (weylOp d a b) ^ (2 * ∏ i, d i) = 1 := by
  let M : ℕ := ∏ i, d i
  rw [weylOp_pow]
  have hph : weylPowPhase d a b (2 * M) = 1 := by
    apply Subtype.ext
    simp only [weylPowPhase, OneMemClass.coe_one]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [omega_zpow_eq_one_iff]
    have hdM : d i ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have heven : 2 * M * (2 * M - 1) / 2 = M * (2 * M - 1) := by
      have hmul : 2 * M * (2 * M - 1) = 2 * (M * (2 * M - 1)) := by ring
      rw [hmul, Nat.mul_div_right _ Nat.zero_lt_two]
    rw [heven, Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdM) _) _
  have hw : weylOp d (fun i ↦ ((2 * M : ℕ) : ℤ) * a i)
      (fun i ↦ ((2 * M : ℕ) : ℤ) * b i) = 1 := by
    rw [← weylOp_zero d]
    refine weylOp_congr d (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
      have hdM : d i ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdM) _) _
    · rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
      have hdM : d i ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdM) _) _
  rw [hph, scalarUnit_one, one_mul, hw]

/-- Standard basis Weyl generators satisfy $W(e_j, 0)^{d_j} = 1$ and $W(0, e_j)^{d_j} = 1$. -/
theorem weylOp_basis_pow_card {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (j : Fin k) :
    (weylOp d (Pi.single j 1) 0) ^ (d j) = 1 ∧ (weylOp d 0 (Pi.single j 1)) ^ (d j) = 1 := by
  constructor
  · rw [weylOp_pow]
    have hph : weylPowPhase d (Pi.single j 1) 0 (d j) = 1 :=
      Subtype.ext (by simp [weylPowPhase])
    have hw : weylOp d (fun i ↦ (d j : ℤ) * Pi.single (M := fun _ ↦ ℤ) j 1 i)
        (fun i ↦ (d j : ℤ) * (0 : Fin k → ℤ) i) = 1 := by
      rw [← weylOp_zero d]
      refine weylOp_congr d (fun i ↦ ?_) (fun _ ↦ by simp)
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hph, scalarUnit_one, one_mul, hw]
  · rw [weylOp_pow]
    have hph : weylPowPhase d 0 (Pi.single j 1) (d j) = 1 :=
      Subtype.ext (by simp [weylPowPhase])
    have hw : weylOp d (fun i ↦ (d j : ℤ) * (0 : Fin k → ℤ) i)
        (fun i ↦ (d j : ℤ) * Pi.single (M := fun _ ↦ ℤ) j 1 i) = 1 := by
      rw [← weylOp_zero d]
      refine weylOp_congr d (fun _ ↦ by simp) (fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hph, scalarUnit_one, one_mul, hw]

/-- Weyl commutation relation:
$W(a_1, b_1) W(a_2, b_2) = (\prod_i \omega_{d_i}^{a_{2,i} b_{1,i} - a_{1,i} b_{2,i}})
W(a_2, b_2) W(a_1, b_1)$. -/
theorem weylOp_comm {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    weylOp d a₁ b₁ * weylOp d a₂ b₂ =
      scalarUnit (MultiIdx d)
        ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
      (weylOp d a₂ b₂ * weylOp d a₁ b₁) := by
  rw [weylOp_mul d a₁ b₁ a₂ b₂, weylOp_mul d a₂ b₂ a₁ b₁, add_comm a₂ a₁, add_comm b₂ b₁,
    ← mul_assoc, scalarUnit_mul]
  congr 2
  apply Subtype.ext
  simp only [Submonoid.coe_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_add₀ (omega_ne_zero (d i)), sub_add_cancel]

/-! ### Remark 2.1: Projective linear vs. projective unitary normalizers -/

/-- Coercion from $\mathrm{U}(\iota)$ into the matrix general linear group
$\mathrm{GL}_\iota(\mathbb{C}) = (\mathrm{M}_\iota(\mathbb{C}))^\times$. -/
def unitaryToGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (Matrix ι ι ℂ)ˣ where
  val := U.1
  inv := (U⁻¹).1
  val_inv := by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  inv_val := by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]

/-- Underlying matrix of `unitaryToGL U`. -/
@[simp]
theorem unitaryToGL_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (unitaryToGL U).val = U.1 := by rfl

/-- Underlying inverse matrix of `unitaryToGL U`. -/
theorem unitaryToGL_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (↑(unitaryToGL U)⁻¹ : Matrix ι ι ℂ) = (U⁻¹).1 := by rfl

/-- Conjugation homomorphism $\mathrm{Ad} : \mathrm{GL}_\iota(\mathbb{C}) \to^*
\mathrm{Aut}(\mathrm{M}_\iota(\mathbb{C}))$. -/
def adGL {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι ℂ)ˣ →* MulAut (Matrix ι ι ℂ) where
  toFun M :=
    { toFun := fun X ↦ M.val * X * (↑M⁻¹ : Matrix ι ι ℂ)
      invFun := fun X ↦ (↑M⁻¹ : Matrix ι ι ℂ) * X * M.val
      left_inv := fun X ↦ by
        calc
          (↑M⁻¹ : Matrix ι ι ℂ) * (M.val * X * (↑M⁻¹ : Matrix ι ι ℂ)) * M.val
              = ((↑M⁻¹ : Matrix ι ι ℂ) * M.val) * (X * ((↑M⁻¹ : Matrix ι ι ℂ) * M.val)) := by
            simp only [mul_assoc]
          _ = X := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
      right_inv := fun X ↦ by
        calc
          M.val * ((↑M⁻¹ : Matrix ι ι ℂ) * X * M.val) * (↑M⁻¹ : Matrix ι ι ℂ)
              = (M.val * (↑M⁻¹ : Matrix ι ι ℂ)) * (X * (M.val * (↑M⁻¹ : Matrix ι ι ℂ))) := by
            simp only [mul_assoc]
          _ = X := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]
      map_mul' := fun X Y ↦ by
        calc
          M.val * (X * Y) * (↑M⁻¹ : Matrix ι ι ℂ)
              = M.val * (X * (1 * (Y * (↑M⁻¹ : Matrix ι ι ℂ)))) := by
            simp only [one_mul, mul_assoc]
          _ = M.val * (X * (((↑M⁻¹ : Matrix ι ι ℂ) * M.val) * (Y * (↑M⁻¹ : Matrix ι ι ℂ)))) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = (M.val * X * (↑M⁻¹ : Matrix ι ι ℂ)) * (M.val * Y * (↑M⁻¹ : Matrix ι ι ℂ)) := by
            simp only [mul_assoc] }
  map_one' := by
    ext X : 1
    simp
  map_mul' M N := by
    ext X : 1
    dsimp
    simp only [Units.val_mul, mul_inv_rev, mul_assoc]

/-- Evaluation of `adGL M` on a matrix $X$. -/
@[simp]
theorem adGL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι ℂ) :
    adGL M X = M.val * X * (↑M⁻¹ : Matrix ι ι ℂ) := by rfl

/-- `adGL` restricts on `unitaryToGL` to `adUnit`. -/
@[simp]
theorem adGL_unitaryToGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    adGL (unitaryToGL U) = adUnit U := by
  ext X : 1
  rw [adGL_apply, adUnit_apply, unitaryToGL_val, unitaryToGL_inv]

/-- Projective unitary group $\overline{\mathrm{U}}(\iota) \le
\mathrm{Aut}(\mathrm{M}_\iota(\mathbb{C}))$. -/
def projUnit (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (MulAut (Matrix ι ι ℂ)) :=
  (adUnit (ι := ι)).range

/-- Projective general linear group $\overline{\mathrm{GL}}(\iota, \mathbb{C}) \le
\mathrm{Aut}(\mathrm{M}_\iota(\mathbb{C}))$. -/
def projGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (MulAut (Matrix ι ι ℂ)) :=
  (adGL (ι := ι)).range

/-- The projective unitary group is contained in $\overline{\mathrm{GL}}(\iota, \mathbb{C})$. -/
theorem projUnit_le_projGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    projUnit ι ≤ projGL ι := by
  rintro φ ⟨U, rfl⟩
  exact ⟨unitaryToGL U, adGL_unitaryToGL U⟩

/-- The projective Clifford group is the normalizer of $\overline{\mathcal{H}}_d$ inside
$\overline{\mathrm{U}}(N)$. -/
theorem projCliffordGroup_eq_normalizer_projUnit {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    projCliffordGroup d = Subgroup.normalizer (projHeisenbergGroup d : Set _) ⊓
      projUnit (MultiIdx d) := by
  ext φ
  simp only [Subgroup.mem_inf, Subgroup.mem_normalizer_iff, projUnit, MonoidHom.mem_range]
  constructor
  · intro hφ
    rw [mem_projCliffordGroup_iff] at hφ
    rcases hφ with ⟨U, hU, rfl⟩
    refine ⟨fun ψ ↦ ?_, U, rfl⟩
    constructor
    · intro hψ
      rw [mem_projHeisenbergGroup_iff] at hψ ⊢
      rcases hψ with ⟨H, hH, rfl⟩
      refine ⟨U * H * U⁻¹, ?_, by simp [map_mul, map_inv]⟩
      exact (mem_cliffordGroup_iff d U).mp hU H |>.mp hH
    · intro hψ
      rw [mem_projHeisenbergGroup_iff] at hψ ⊢
      rcases hψ with ⟨H, hH, hUH⟩
      have hψ_eq : ψ = adUnit (U⁻¹ * H * U) := by
        calc
          ψ = (adUnit U)⁻¹ * (adUnit U * ψ * (adUnit U)⁻¹) * adUnit U := by group
          _ = (adUnit U)⁻¹ * adUnit H * adUnit U := by rw [← hUH]
          _ = adUnit (U⁻¹ * H * U) := by simp [map_mul, map_inv]
      have hconj : U * (U⁻¹ * H * U) * U⁻¹ = H := by group
      have hconj_mem : U * (U⁻¹ * H * U) * U⁻¹ ∈ heisenbergGroup d := by rwa [hconj]
      have hmem : U⁻¹ * H * U ∈ heisenbergGroup d :=
        ((mem_cliffordGroup_iff d U).mp hU (U⁻¹ * H * U)).mpr hconj_mem
      exact ⟨U⁻¹ * H * U, hmem, hψ_eq.symm⟩
  · rintro ⟨hnorm, U, rfl⟩
    rw [mem_projCliffordGroup_iff]
    refine ⟨U, (mem_cliffordGroup_iff d U).mpr fun H ↦ ?_, rfl⟩
    rw [← adUnit_mem_projHeisenbergGroup_iff d H, ← adUnit_mem_projHeisenbergGroup_iff d,
      map_mul, map_mul, map_inv]
    exact hnorm (adUnit H)

private lemma adGL_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : (Matrix ι ι ℂ)ˣ) :
    adGL A = adGL B ↔ ∃ c : ℂ, c ≠ 0 ∧ A.val = c • B.val := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let V : (Matrix ι ι ℂ)ˣ := B⁻¹ * A
    have hV : adGL V = 1 := by simp [V, h]
    have hcomm : ∀ X : Matrix ι ι ℂ, V.val * X = X * V.val := by
      intro X
      have hX : V.val * X * (↑V⁻¹ : Matrix ι ι ℂ) = X := DFunLike.congr_fun hV X
      calc
        V.val * X = (V.val * X * (↑V⁻¹ : Matrix ι ι ℂ)) * V.val := by
          rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = X * V.val := by rw [hX]
    have hdiag : ∀ i j : ι, i ≠ j → V.val i j = 0 := by
      intro i j hij
      have h1 := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
      simpa [Matrix.mul_apply, Matrix.single_apply, Ne.symm hij] using h1
    have hconst : ∀ i : ι, V.val i i = V.val i₀ i₀ := by
      intro i
      have h1 := congr_fun (congr_fun (hcomm (Matrix.single i i₀ 1)) i) i₀
      simpa [Matrix.mul_apply, Matrix.single_apply] using h1
    have hV_eq : V.val = V.val i₀ i₀ • (1 : Matrix ι ι ℂ) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hconst]
      · simp [hij, hdiag i j hij]
    have hc_ne : V.val i₀ i₀ ≠ 0 := by
      intro hc0
      have h0 : V.val = 0 := by rw [hV_eq, hc0, zero_smul]
      have h1 := congr_fun (congr_fun (by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one] :
          (↑V⁻¹ : Matrix ι ι ℂ) * V.val = 1) i₀) i₀
      rw [h0, Matrix.mul_zero] at h1
      simp at h1
    refine ⟨V.val i₀ i₀, hc_ne, ?_⟩
    calc
      A.val = (B * V).val := by simp [V]
      _ = B.val * V.val := Units.val_mul B V
      _ = V.val i₀ i₀ • B.val := by
        conv_lhs => rw [hV_eq, mul_smul_comm, mul_one]
  · rintro ⟨c, hc, hAB⟩
    have hinv : (↑A⁻¹ : Matrix ι ι ℂ) = c⁻¹ • (↑B⁻¹ : Matrix ι ι ℂ) := by
      have hcA : c • (↑A⁻¹ : Matrix ι ι ℂ) = (↑B⁻¹ : Matrix ι ι ℂ) := by
        calc
          c • (↑A⁻¹ : Matrix ι ι ℂ)
              = ((↑B⁻¹ : Matrix ι ι ℂ) * B.val) * (c • (↑A⁻¹ : Matrix ι ι ℂ)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = (↑B⁻¹ : Matrix ι ι ℂ) * ((c • B.val) * (↑A⁻¹ : Matrix ι ι ℂ)) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (↑B⁻¹ : Matrix ι ι ℂ) * (A.val * (↑A⁻¹ : Matrix ι ι ℂ)) := by rw [hAB]
          _ = (↑B⁻¹ : Matrix ι ι ℂ) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [← hcA, smul_smul, inv_mul_cancel₀ hc, one_smul]
    ext X : 1
    simp only [adGL_apply, hAB, hinv, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [inv_mul_cancel₀ hc, one_smul]

private lemma matrix_conj_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι ℂ) (m : ℕ) :
    (M.val * X * (↑M⁻¹ : Matrix ι ι ℂ)) ^ m = M.val * X ^ m * (↑M⁻¹ : Matrix ι ι ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (M.val * X ^ m * (↑M⁻¹ : Matrix ι ι ℂ)) * (M.val * X * (↑M⁻¹ : Matrix ι ι ℂ))
          = M.val * X ^ m * ((↑M⁻¹ : Matrix ι ι ℂ) * M.val) * X * (↑M⁻¹ : Matrix ι ι ℂ) := by
        simp only [mul_assoc]
      _ = M.val * (X ^ m * X) * (↑M⁻¹ : Matrix ι ι ℂ) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        simp only [mul_assoc]

/-- Remark 2.1: Every projective linear transformation normalizing $\overline{\mathcal{H}}_d$
is induced by a unitary matrix, so $N_{\overline{\mathrm{GL}}(N, \mathbb{C})}
(\overline{\mathcal{H}}_d) \le \overline{\mathrm{U}}(N)$. -/
theorem normalizer_projGL_le_projUnit {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Subgroup.normalizer (projHeisenbergGroup d : Set _) ⊓ projGL (MultiIdx d) ≤
      projUnit (MultiIdx d) := by
  rintro φ ⟨hnorm, M, rfl⟩
  have hne : Nonempty (MultiIdx d) := ⟨fun _ ↦ 0⟩
  have hcomm : ∀ a b : Fin k → ℤ,
      (M.valᴴ * M.val) * (weylOp d a b).1 = (weylOp d a b).1 * (M.valᴴ * M.val) := by
    intro a b
    have hmem : adGL M * adUnit (weylOp d a b) * (adGL M)⁻¹ ∈ projHeisenbergGroup d := by
      refine (hnorm (adUnit (weylOp d a b))).mp ?_
      exact (mem_projHeisenbergGroup_iff d _).mpr
        ⟨weylOp d a b, weylOp_mem_heisenbergGroup d a b, rfl⟩
    rcases (mem_projHeisenbergGroup_iff d _).mp hmem with ⟨H, hH, hEq⟩
    rcases (mem_heisenbergGroup_iff d H).mp hH with ⟨z, a', b', rfl⟩
    have hLHS : adGL M * adUnit (weylOp d a b) * (adGL M)⁻¹ =
        adGL (M * unitaryToGL (weylOp d a b) * M⁻¹) := by
      simp [map_mul, map_inv]
    have hRHS : adUnit (scalarUnit (MultiIdx d) z * weylOp d a' b') =
        adGL (unitaryToGL (weylOp d a' b')) := by
      simp [map_mul]
    rw [hLHS, hRHS, adGL_eq_iff] at hEq
    rcases hEq with ⟨c, _, hc_eq⟩
    simp only [Units.val_mul, unitaryToGL_val] at hc_eq
    have hpow := congrArg (· ^ (2 * ∏ i, d i)) hc_eq
    have hpow_ne : 2 * ∏ i, d i ≠ 0 :=
      mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (d i))
    have hW1 : (weylOp d a b).1 ^ (2 * ∏ i, d i) = 1 := by
      rw [← SubmonoidClass.coe_pow, weylOp_pow_two_mul_prod, Submonoid.coe_one]
    have hW2 : (weylOp d a' b').1 ^ (2 * ∏ i, d i) = 1 := by
      rw [← SubmonoidClass.coe_pow, weylOp_pow_two_mul_prod, Submonoid.coe_one]
    rw [smul_pow, matrix_conj_pow, hW1, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      hW2] at hpow
    have hc_pow : c ^ (2 * ∏ i, d i) = 1 := by
      simpa using (congr_fun (congr_fun hpow 0) 0).symm
    have hc_norm : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc_pow hpow_ne
    have hc_star : star c * c = 1 := by
      simp [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc_norm]
    have hconj_eq : (M.val * (weylOp d a b).1 * (↑M⁻¹ : Matrix (MultiIdx d) (MultiIdx d) ℂ))ᴴ *
        (M.val * (weylOp d a b).1 * (↑M⁻¹ : Matrix (MultiIdx d) (MultiIdx d) ℂ)) = 1 := by
      have hW_conj : (weylOp d a' b').1ᴴ * (weylOp d a' b').1 = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
      rwa [hc_eq, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul, hc_star, one_smul] at hW_conj
    have hinv_conj : M.valᴴ * (↑M⁻¹ : Matrix (MultiIdx d) (MultiIdx d) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.conjTranspose_one]
    have hstep : M.valᴴ * M.val = (weylOp d a b).1ᴴ * (M.valᴴ * M.val) * (weylOp d a b).1 := by
      calc
        M.valᴴ * M.val = M.valᴴ * 1 * M.val := by rw [mul_one]
        _ = M.valᴴ *
              ((M.val * (weylOp d a b).1 * (↑M⁻¹ : Matrix _ _ ℂ))ᴴ *
                (M.val * (weylOp d a b).1 * (↑M⁻¹ : Matrix _ _ ℂ))) * M.val := by rw [hconj_eq]
        _ = (M.valᴴ * (↑M⁻¹ : Matrix _ _ ℂ)ᴴ) * (weylOp d a b).1ᴴ * (M.valᴴ * M.val) *
              (weylOp d a b).1 * ((↑M⁻¹ : Matrix _ _ ℂ) * M.val) := by
          simp only [Matrix.conjTranspose_mul, mul_assoc]
        _ = (weylOp d a b).1ᴴ * (M.valᴴ * M.val) * (weylOp d a b).1 := by
          rw [hinv_conj, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
    have hW_mul : (weylOp d a b).1 * (weylOp d a b).1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      simp
    calc
      (M.valᴴ * M.val) * (weylOp d a b).1
          = ((weylOp d a b).1 * (weylOp d a b).1ᴴ) * ((M.valᴴ * M.val) * (weylOp d a b).1) := by
        rw [hW_mul, one_mul]
      _ = (weylOp d a b).1 * ((weylOp d a b).1ᴴ * (M.valᴴ * M.val) * (weylOp d a b).1) := by
        simp only [mul_assoc]
      _ = (weylOp d a b).1 * (M.valᴴ * M.val) := by rw [← hstep]
  obtain ⟨r, hr⟩ := eq_smul_one_of_comm_weylOp d (M.valᴴ * M.val) hcomm
  let S : ℝ := ∑ x : MultiIdx d, Complex.normSq (M.val x 0)
  have hr_eq : r = (S : ℂ) := by
    have h00 := congr_fun (congr_fun hr 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, RCLike.star_def] at h00
    dsimp only [S]
    simp only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
    exact h00.symm
  have hS_pos : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ Complex.normSq_nonneg _) ?_
    intro hS0
    have hcol0 : ∀ x : MultiIdx d, M.val x 0 = 0 := by
      intro x
      have hx_le : Complex.normSq (M.val x 0) ≤ S :=
        Finset.single_le_sum (f := fun y ↦ Complex.normSq (M.val y 0))
          (fun y _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ x)
      have hx0 : Complex.normSq (M.val x 0) = 0 :=
        le_antisymm (hS0 ▸ hx_le) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp hx0
    have hinv_eq : (↑M⁻¹ : Matrix (MultiIdx d) (MultiIdx d) ℂ) * M.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 := congr_fun (congr_fun hinv_eq 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, hcol0, mul_zero,
      Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  let s : ℝ := Real.sqrt S
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  have hs_sq : s * s = S := Real.mul_self_sqrt hS_pos.le
  let Umat : Matrix (MultiIdx d) (MultiIdx d) ℂ := ((s⁻¹ : ℝ) : ℂ) • M.val
  have hU_mem : Umat ∈ Matrix.unitaryGroup (MultiIdx d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul]
    simp only [Umat, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
      smul_smul, hr, hr_eq]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * (S : ℂ)) = 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hs_sq]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hreal : s⁻¹ * s⁻¹ * (s * s) = 1 := by field_simp [hs_ne]
      rw [hreal, Complex.ofReal_one]
    rw [hcoeff, one_smul]
  let U : Matrix.unitaryGroup (MultiIdx d) ℂ := ⟨Umat, hU_mem⟩
  have hM_eq : M.val = (s : ℂ) • (unitaryToGL U).val := by
    simp only [unitaryToGL_val, U, Umat, smul_smul]
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
  have had_eq : adGL M = adUnit U := by
    rw [← adGL_unitaryToGL U]
    exact (adGL_eq_iff M (unitaryToGL U)).mpr
      ⟨(s : ℂ), Complex.ofReal_ne_zero.mpr hs_pos.ne', hM_eq⟩
  exact ⟨U, had_eq.symm⟩

/-- Remark 2.1: $N_{\overline{\mathrm{GL}}(N, \mathbb{C})}(\overline{\mathcal{H}}_d) =
\overline{\mathcal{C}}_d$. -/
theorem normalizer_projGL_eq_projClifford {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Subgroup.normalizer (projHeisenbergGroup d : Set _) ⊓ projGL (MultiIdx d) =
      projCliffordGroup d := by
  apply le_antisymm
  · rw [projCliffordGroup_eq_normalizer_projUnit]
    exact le_inf inf_le_left (normalizer_projGL_le_projUnit d)
  · rw [projCliffordGroup_eq_normalizer_projUnit]
    exact inf_le_inf_left _ (projUnit_le_projGL (MultiIdx d))

end Papers.arxiv_2606_08215
