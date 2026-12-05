module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2609_08783.HolderClasses
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial Spaces on the Unit Cube

Develops the polynomial space `polyDegLeSubmodule d ℓ` of polynomials on `EuclideanSpace ℝ (Fin d)`
of total degree at most `ℓ`, its combinatorial dimension `polyDim d ℓ = Nat.choose (d + ℓ) ℓ`,
the canonical monomial basis, uniform boundedness and Lipschitz continuity of arbitrary bases on
`[0, 1]^d`, and open-set spanning/uniqueness on `(0, 1)^d`.

## Main declarations

* `Papers.«arxiv-2609.08783».polyDim`, `monomialFn`, `polyDegLeSubmodule`: combinatorial dimension
  `q_{d,ℓ} = (d + ℓ).choose ℓ`, monomials, and degree-`≤ ℓ` polynomial subspace `𝒫_{≤ℓ}`.
* `Papers.«arxiv-2609.08783».canonicalPolyBasis`: canonical basis of `polyDegLeSubmodule d ℓ`
  indexed by `Fin (polyDim d ℓ)`.
* `Papers.«arxiv-2609.08783».finrank_polyDegLeSubmodule`: `finrank ℝ (polyDegLeSubmodule d ℓ) =
  polyDim d ℓ`.
* `Papers.«arxiv-2609.08783».basis_bounded_and_lipschitz`: uniform `ℓ₂` boundedness and Lipschitz
  continuity on `unitCube d` for any basis `ψ`.
* `Papers.«arxiv-2609.08783».basis_eq_zero_of_eq_zero_on_openUnitCube`: open-set uniqueness of
  basis linear combinations on `(0, 1)^d`.

## Source correspondence

* `m.tex`, Section 3 (`sec:est_low_reg`, line 281): polynomial space `𝒫_{≤ℓ}`, dimension
  `q = (d + ℓ).choose ℓ`, and basis boundedness/Lipschitz properties on `[0, 1]^d`.
* `m.tex`, Appendix A.2 (`lem:pe-availability` proof, line 1195): linear independence of basis
  evaluations on `(0, 1)^d`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2609_08783

/-- Combinatorial dimension `q_{d, ℓ} = (d + ℓ).choose ℓ` of degree-`≤ ℓ` polynomials in `d`
variables (`m.tex:281`). -/
def polyDim (d ℓ : ℕ) : ℕ :=
  Nat.choose (d + ℓ) ℓ

lemma polyDim_def (d ℓ : ℕ) : polyDim d ℓ = Nat.choose (d + ℓ) ℓ := by rfl

lemma polyDim_pos (d ℓ : ℕ) : 0 < polyDim d ℓ := by
  rw [polyDim_def]
  exact Nat.choose_pos (Nat.le_add_left ℓ d)

/-- Monomial function `u ↦ ∏ j, (u j)^{ν j}` on `EuclideanSpace ℝ (Fin d)`. -/
def monomialFn {d : ℕ} (ν : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, u j ^ ν j

lemma monomialFn_def {d : ℕ} (ν : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    monomialFn ν u = ∏ j : Fin d, u j ^ ν j := by rfl

@[simp]
lemma monomialFn_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    monomialFn 0 u = 1 := by
  simp [monomialFn_def]

lemma monomialFn_add {d : ℕ} (μ ν : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    monomialFn (μ + ν) u = monomialFn μ u * monomialFn ν u := by
  simp only [monomialFn_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma contDiff_monomialFn {d : ℕ} (ν : Fin d → ℕ) :
    ContDiff ℝ ∞ (monomialFn ν) := by
  rw [show monomialFn ν = fun u => ∏ j ∈ (Finset.univ : Finset (Fin d)), u j ^ ν j by
    ext u; rw [monomialFn_def]]
  refine contDiff_prod fun j _ => ?_
  have hproj : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin d) => u j) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) j).contDiff
  exact hproj.pow (ν j)

/-- Subspace `𝒫_{≤ℓ}` of polynomials on `EuclideanSpace ℝ (Fin d)` of total degree at most `ℓ`. -/
noncomputable def polyDegLeSubmodule (d ℓ : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range fun ν : multiIndexFinsetLe d ℓ => monomialFn ν.1)

lemma polyDegLeSubmodule_def (d ℓ : ℕ) :
    polyDegLeSubmodule d ℓ =
      Submodule.span ℝ (Set.range fun ν : multiIndexFinsetLe d ℓ => monomialFn ν.1) := by rfl

lemma monomialFn_mem_polyDegLeSubmodule {d ℓ : ℕ} {ν : Fin d → ℕ}
    (hν : ν ∈ multiIndexFinsetLe d ℓ) :
    monomialFn ν ∈ polyDegLeSubmodule d ℓ := by
  rw [polyDegLeSubmodule_def]
  exact Submodule.subset_span ⟨⟨ν, hν⟩, rfl⟩

lemma const_mem_polyDegLeSubmodule (d ℓ : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) => c) ∈ polyDegLeSubmodule d ℓ := by
  have h0 : (fun _ : EuclideanSpace ℝ (Fin d) => c) = c • monomialFn (0 : Fin d → ℕ) := by
    ext u
    simp
  rw [h0]
  exact Submodule.smul_mem _ c (monomialFn_mem_polyDegLeSubmodule (zero_mem_multiIndexFinsetLe d ℓ))

lemma polyDegLeSubmodule_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polyDegLeSubmodule d k₁ ≤ polyDegLeSubmodule d k₂ := by
  rw [polyDegLeSubmodule_def, polyDegLeSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨ν, hν⟩, rfl⟩
  have hν' : ν ∈ multiIndexFinsetLe d k₂ :=
    mem_multiIndexFinsetLe_iff.mpr ((mem_multiIndexFinsetLe_iff.mp hν).trans hk)
  exact monomialFn_mem_polyDegLeSubmodule hν'

lemma mul_mem_polyDegLeSubmodule {d k₁ k₂ : ℕ} {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ polyDegLeSubmodule d k₁) (hq : q ∈ polyDegLeSubmodule d k₂) :
    (fun u => p u * q u) ∈ polyDegLeSubmodule d (k₁ + k₂) := by
  rw [polyDegLeSubmodule_def] at hp hq
  refine Submodule.span_induction (p := fun p _ =>
      (fun u => p u * q u) ∈ polyDegLeSubmodule d (k₁ + k₂)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨⟨μ, hμ⟩, rfl⟩
    refine Submodule.span_induction (p := fun q _ =>
        (fun u => monomialFn μ u * q u) ∈ polyDegLeSubmodule d (k₁ + k₂)) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨⟨ν, hν⟩, rfl⟩
      have hadd : (fun u => monomialFn μ u * monomialFn ν u) = monomialFn (μ + ν) := by
        ext u
        exact (monomialFn_add μ ν u).symm
      rw [hadd]
      refine monomialFn_mem_polyDegLeSubmodule (mem_multiIndexFinsetLe_iff.mpr ?_)
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact add_le_add (mem_multiIndexFinsetLe_iff.mp hμ) (mem_multiIndexFinsetLe_iff.mp hν)
    · convert (polyDegLeSubmodule d (k₁ + k₂)).zero_mem using 1
      ext u; simp
    · intro a b _ _ ha hb
      convert (polyDegLeSubmodule d (k₁ + k₂)).add_mem ha hb using 1
      ext u; simp [mul_add]
    · intro r a _ ha
      convert (polyDegLeSubmodule d (k₁ + k₂)).smul_mem r ha using 1
      ext u; simp [smul_eq_mul, mul_left_comm]
  · convert (polyDegLeSubmodule d (k₁ + k₂)).zero_mem using 1
    ext u; simp
  · intro a b _ _ ha hb
    convert (polyDegLeSubmodule d (k₁ + k₂)).add_mem ha hb using 1
    ext u; simp [add_mul]
  · intro r a _ ha
    convert (polyDegLeSubmodule d (k₁ + k₂)).smul_mem r ha using 1
    ext u; simp [smul_eq_mul, mul_assoc]

lemma affine_coord_mem_polyDegLeSubmodule {d : ℕ} (j : Fin d) (a b : ℝ) :
    (fun u : EuclideanSpace ℝ (Fin d) => a * u j + b) ∈ polyDegLeSubmodule d 1 := by
  have he : Pi.single j 1 ∈ multiIndexFinsetLe d 1 := by
    rw [mem_multiIndexFinsetLe_iff]
    simp
  have hm : ∀ u : EuclideanSpace ℝ (Fin d), u j = monomialFn (Pi.single j 1) u := by
    intro u
    rw [monomialFn_def]
    simp [Pi.single_apply]
  have h1 : (fun u : EuclideanSpace ℝ (Fin d) => a * u j) ∈ polyDegLeSubmodule d 1 := by
    rw [show (fun u : EuclideanSpace ℝ (Fin d) => a * u j) =
        a • monomialFn (Pi.single j 1) by ext u; simp [hm u]]
    exact Submodule.smul_mem _ a (monomialFn_mem_polyDegLeSubmodule he)
  exact Submodule.add_mem _ h1 (const_mem_polyDegLeSubmodule d 1 b)

lemma contDiff_of_mem_polyDegLeSubmodule {d ℓ : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ polyDegLeSubmodule d ℓ) : ContDiff ℝ ∞ p := by
  rw [polyDegLeSubmodule_def] at hp
  refine Submodule.span_induction (p := fun g _ => ContDiff ℝ ∞ g) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨⟨ν, _⟩, rfl⟩
    exact contDiff_monomialFn ν
  · exact contDiff_const
  · intro _ _ _ _ hf hg
    exact hf.add hg
  · intro r _ _ hf
    exact contDiff_const.mul hf

/-- Every element of `𝒫_{≤ℓ}` that vanishes on `(0, 1)^d` vanishes identically on `ℝ^d`. -/
theorem eq_zero_of_mem_polyDegLeSubmodule_eq_zero_on_openUnitCube {d ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ polyDegLeSubmodule d ℓ)
    (hvan : ∀ u ∈ openUnitCube d, p u = 0) : p = 0 := by
  rw [polyDegLeSubmodule_def] at hp
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ ν : multiIndexFinsetLe d ℓ,
      MvPolynomial.C (c ν) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν.1) 1
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Ioo (0 : ℝ) 1
  have hS_open : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hS_int : (interior S).Nonempty := by
    rw [hS_open.interior_eq]
    exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have heval : ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
    intro x hx
    have hx_cube : WithLp.toLp 2 x ∈ openUnitCube d :=
      mem_openUnitCube_iff.mpr fun j => hx j (Set.mem_univ j)
    have hp_val : p (WithLp.toLp 2 x) = 0 := hvan _ hx_cube
    rw [← hc] at hp_val
    simpa [P, monomialFn_def, Finsupp.sum_fintype, MvPolynomial.eval_sum,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype, smul_eq_mul] using hp_val
  have hP0 : P = 0 := MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hS_int heval
  have hc0 : ∀ ν : multiIndexFinsetLe d ℓ, c ν = 0 := by
    intro ν
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin d) ℝ =>
      Q.coeff (Finsupp.equivFunOnFinite.symm ν.1)) hP0
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single ν] at hcoeff
    · simpa using hcoeff
    · intro μ _ hμν
      have hne : Finsupp.equivFunOnFinite.symm μ.1 ≠ Finsupp.equivFunOnFinite.symm ν.1 := by
        intro heq
        exact hμν (Subtype.ext ((Finsupp.equivFunOnFinite.symm).injective heq))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ ν) hmem
  rw [← hc]
  ext u
  simp [Finsupp.sum_fintype, hc0]

/-- Card of `multiIndexFinsetLe d ℓ` equals `polyDim d ℓ = (d + ℓ).choose ℓ`. -/
theorem card_multiIndexFinsetLe (d ℓ : ℕ) :
    (multiIndexFinsetLe d ℓ).card = polyDim d ℓ := by
  rw [polyDim_def]
  induction d generalizing ℓ with
  | zero =>
    have huniv : multiIndexFinsetLe 0 ℓ = Finset.univ := by
      ext ν
      simp only [Finset.mem_univ, iff_true]
      exact mem_multiIndexFinsetLe_iff.mpr (by simp)
    simp [huniv]
  | succ d ih =>
    let split : (Fin (d + 1) → ℕ) ≃ (Fin d → ℕ) × ℕ :=
      ⟨fun ν => (fun j => ν j.castSucc, ν (Fin.last d)),
       fun p => Fin.snoc p.1 p.2,
       fun ν => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i,
       fun ⟨f, k⟩ => by ext <;> simp⟩
    let target : Finset ((Fin d → ℕ) × ℕ) :=
      (Finset.range (ℓ + 1)).sigma (fun k => multiIndexFinsetLe d (ℓ - k))
        |>.map ⟨fun ⟨k, μ⟩ => (μ, k), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
    have hcard : (multiIndexFinsetLe (d + 1) ℓ).card = target.card := by
      refine Finset.card_bij (fun ν _ => split ν) ?_ (fun a _ b _ hab => split.injective hab) ?_
      · intro ν hν
        have hsum := mem_multiIndexFinsetLe_iff.mp hν
        rw [Fin.sum_univ_castSucc] at hsum
        have hk : ν (Fin.last d) ∈ Finset.range (ℓ + 1) :=
          Finset.mem_range.mpr (by omega)
        have hμ : (fun j => ν j.castSucc) ∈ multiIndexFinsetLe d (ℓ - ν (Fin.last d)) :=
          mem_multiIndexFinsetLe_iff.mpr (by omega)
        simp only [target, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
        exact ⟨⟨ν (Fin.last d), fun j => ν j.castSucc⟩, ⟨Finset.mem_range.mp hk, hμ⟩, rfl⟩
      · rintro ⟨μ, k⟩ hm
        simp only [target, Finset.mem_map, Finset.mem_sigma, Finset.mem_range] at hm
        obtain ⟨⟨k', μ'⟩, ⟨hk', hμ'⟩, heq⟩ := hm
        have hkeq : k' = k := congrArg Prod.snd heq
        have hμeq : μ' = μ := congrArg Prod.fst heq
        subst hkeq hμeq
        have hk_le : k' ≤ ℓ := Nat.lt_succ_iff.mp hk'
        have hsum' : ∑ j : Fin d, μ' j ≤ ℓ - k' := mem_multiIndexFinsetLe_iff.mp hμ'
        refine ⟨Fin.snoc μ' k', mem_multiIndexFinsetLe_iff.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
        · ext i <;> simp [split]
    rw [hcard]
    simp only [target, Finset.card_map, Finset.card_sigma]
    have hsum_ih : ∑ k ∈ Finset.range (ℓ + 1), (multiIndexFinsetLe d (ℓ - k)).card =
        ∑ j ∈ Finset.range (ℓ + 1), Nat.choose (d + j) j := by
      rw [← Finset.sum_range_reflect (fun j => Nat.choose (d + j) j) (ℓ + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show ℓ + 1 - 1 - k = ℓ - k from by omega]
      exact ih (ℓ - k)
    rw [hsum_ih]
    clear hcard hsum_ih target split
    induction ℓ with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, show d + 1 + m = d + m + 1 from by omega,
        show d + (m + 1) = d + m + 1 from by omega, ← Nat.choose_succ_succ (d + m + 1) m]
      congr 1
      omega

private lemma linearIndependent_monomialFn (d ℓ : ℕ) :
    LinearIndependent ℝ (fun ν : multiIndexFinsetLe d ℓ =>
      (⟨monomialFn ν.1, monomialFn_mem_polyDegLeSubmodule ν.2⟩ : polyDegLeSubmodule d ℓ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ν
  have hsum : (∑ μ : multiIndexFinsetLe d ℓ, c μ • monomialFn μ.1) = 0 := by
    ext u
    have hu := congrArg (fun f : polyDegLeSubmodule d ℓ =>
      (f : EuclideanSpace ℝ (Fin d) → ℝ) u) hc
    simpa [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using hu
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ μ : multiIndexFinsetLe d ℓ,
      MvPolynomial.C (c μ) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm μ.1) 1
  have hP0 : P = 0 := by
    let S : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Ioo (0 : ℝ) 1
    have hS_open : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    refine MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior
      (S := S) ?_ fun x _ => ?_
    · rw [hS_open.interior_eq]
      exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
    · have hu := congrFun hsum (WithLp.toLp 2 x)
      simpa [P, monomialFn_def, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_monomial, Finsupp.prod_fintype,
        Finset.sum_apply, smul_eq_mul] using hu
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin d) ℝ =>
    Q.coeff (Finsupp.equivFunOnFinite.symm ν.1)) hP0
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single ν] at hcoeff
  · simpa using hcoeff
  · intro μ _ hμν
    have hne : Finsupp.equivFunOnFinite.symm μ.1 ≠ Finsupp.equivFunOnFinite.symm ν.1 := by
      intro heq
      exact hμν (Subtype.ext ((Finsupp.equivFunOnFinite.symm).injective heq))
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ ν) hmem

/-- Canonical monomial basis of `polyDegLeSubmodule d ℓ` indexed by `Fin (polyDim d ℓ)`. -/
noncomputable def canonicalPolyBasis (d ℓ : ℕ) :
    Module.Basis (Fin (polyDim d ℓ)) ℝ (polyDegLeSubmodule d ℓ) :=
  let b0 : Module.Basis (multiIndexFinsetLe d ℓ) ℝ (polyDegLeSubmodule d ℓ) :=
    Module.Basis.mk (linearIndependent_monomialFn d ℓ) (by
      rw [top_le_iff, Submodule.eq_top_iff']
      rintro ⟨p, hp⟩
      rw [polyDegLeSubmodule_def] at hp
      refine Submodule.span_induction
        (p := fun q (hq : q ∈ Submodule.span ℝ
          (Set.range fun ν : multiIndexFinsetLe d ℓ => monomialFn ν.1)) =>
          (⟨q, by rw [polyDegLeSubmodule_def]; exact hq⟩ : polyDegLeSubmodule d ℓ) ∈
            Submodule.span ℝ (Set.range fun ν : multiIndexFinsetLe d ℓ =>
              (⟨monomialFn ν.1, monomialFn_mem_polyDegLeSubmodule ν.2⟩ :
                polyDegLeSubmodule d ℓ)))
        ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨ν, rfl⟩
        exact Submodule.subset_span ⟨ν, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y hx hy hx' hy'
        exact Submodule.add_mem _ hx' hy'
      · intro a x hx hx'
        exact Submodule.smul_mem _ a hx')
  b0.reindex ((multiIndexFinsetLe d ℓ).equivFinOfCardEq (card_multiIndexFinsetLe d ℓ))

theorem finrank_polyDegLeSubmodule (d ℓ : ℕ) :
    Module.finrank ℝ (polyDegLeSubmodule d ℓ) = polyDim d ℓ := by
  rw [Module.finrank_eq_card_basis (canonicalPolyBasis d ℓ), Fintype.card_fin]

private lemma euclideanSpace_norm_le_sum_abs {q : ℕ} (v : Fin q → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ k : Fin q, |v k| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |v k|)
      (fun _ _ => abs_nonneg _)

/-- Any basis `ψ : Fin q → polyDegLeSubmodule d ℓ` is uniformly bounded and Lipschitz on
`unitCube d` in Euclidean `ℓ₂` norm (`m.tex:281, 1185`). -/
theorem basis_bounded_and_lipschitz {d ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    (∃ Bψ > 0, ∀ u ∈ unitCube d,
      ‖WithLp.toLp 2 (fun k => (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u)‖ ≤ Bψ) ∧
    (∃ Lψ > 0, ∀ u ∈ unitCube d, ∀ v ∈ unitCube d,
      ‖WithLp.toLp 2 (fun k => (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u -
        (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) v)‖ ≤ Lψ * ‖u - v‖) := by
  have hcomp : ∀ k : Fin q,
      ∃ B > 0, ∃ L > 0,
        (∀ u ∈ unitCube d, |(ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u| ≤ B) ∧
        (∀ u ∈ unitCube d, ∀ v ∈ unitCube d,
          |(ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u -
            (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) v| ≤ L * ‖u - v‖) := by
    intro k
    have hcd : ContDiff ℝ ∞ (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) :=
      contDiff_of_mem_polyDegLeSubmodule (ψ k).2
    have hK := isCompact_unitCube d
    obtain ⟨B0, hB0⟩ := hK.bddAbove_image hcd.continuous.norm.continuousOn
    obtain ⟨L0, hL0⟩ := hK.bddAbove_image (hcd.continuous_fderiv (by simp)).norm.continuousOn
    refine ⟨max B0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      max L0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu => ?_, fun u hu v hv => ?_⟩
    · exact (hB0 ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    · have hmv := (convex_unitCube d).norm_image_sub_le_of_norm_fderiv_le (C := max L0 1)
        (fun z _ => (hcd.differentiable (by simp)).differentiableAt)
        (fun z hz => (hL0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)) hv hu
      simpa [Real.norm_eq_abs] using hmv
  choose Bk hBk_pos Lk hLk_pos hBk hLk using hcomp
  let Bψ : ℝ := (∑ k : Fin q, Bk k) + 1
  let Lψ : ℝ := (∑ k : Fin q, Lk k) + 1
  have hB_pos : 0 < Bψ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ => (hBk_pos k).le) zero_lt_one
  have hL_pos : 0 < Lψ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ => (hLk_pos k).le) zero_lt_one
  refine ⟨⟨Bψ, hB_pos, fun u hu => ?_⟩, ⟨Lψ, hL_pos, fun u hu v hv => ?_⟩⟩
  · refine (euclideanSpace_norm_le_sum_abs _).trans ?_
    calc
      ∑ k : Fin q, |(ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u| ≤ ∑ k : Fin q, Bk k :=
        Finset.sum_le_sum fun k _ => hBk k u hu
      _ ≤ Bψ := le_add_of_nonneg_right zero_le_one
  · refine (euclideanSpace_norm_le_sum_abs _).trans ?_
    calc
      ∑ k : Fin q, |(ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u -
          (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) v|
          ≤ ∑ k : Fin q, Lk k * ‖u - v‖ :=
        Finset.sum_le_sum fun k _ => hLk k u hu v hv
      _ = (∑ k : Fin q, Lk k) * ‖u - v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ Lψ * ‖u - v‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg _)

/-- Open-set linear independence for any basis `ψ` of `𝒫_{≤ℓ}` (`m.tex:1195`). -/
theorem basis_eq_zero_of_eq_zero_on_openUnitCube {d ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {a : Fin q → ℝ}
    (hvan : ∀ u ∈ openUnitCube d, ∑ k : Fin q, a k * (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u = 0) :
    a = 0 := by
  let p : polyDegLeSubmodule d ℓ := ∑ k : Fin q, a k • ψ k
  have hp0 : (p : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
    refine eq_zero_of_mem_polyDegLeSubmodule_eq_zero_on_openUnitCube p.2 fun u hu => ?_
    simpa [p, Finset.sum_apply, smul_eq_mul] using hvan u hu
  have hp_sub : p = 0 := Subtype.ext hp0
  ext k
  exact Fintype.linearIndependent_iff.mp ψ.linearIndependent a hp_sub k

/-- Every element of `polyDegLeSubmodule d ℓ` expands as a linear combination of any basis `ψ`. -/
theorem mem_polyDegLeSubmodule_exists_coord {d ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ polyDegLeSubmodule d ℓ) :
    ∃ c : Fin q → ℝ, ∀ u : EuclideanSpace ℝ (Fin d),
      p u = ∑ k : Fin q, c k * (ψ k : EuclideanSpace ℝ (Fin d) → ℝ) u := by
  let v : polyDegLeSubmodule d ℓ := ⟨p, hp⟩
  refine ⟨fun k => ψ.repr v k, fun u => ?_⟩
  have hsum := congrArg (fun w : polyDegLeSubmodule d ℓ =>
    (w : EuclideanSpace ℝ (Fin d) → ℝ) u) (ψ.sum_repr v)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hsum
  exact hsum.symm

end Papers.arxiv_2609_08783
